//! A session that is replayed when its test is over: everything that the test did is done again in
//! another session that has no components, from the journal alone. All results must be the same.

use abel_compiler::emit::Options;
use abel_compiler::{DefId, NoLoader};
use abel_session::journal::Effect;
use abel_session::{Branch, Error, Image, Open, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::collections::{HashMap, VecDeque};
use std::ops::{Deref, DerefMut};
use std::sync::{Arc, Mutex};

/// What a test did.
enum Step {
    /// With whether `*1` is kept.
    Eval(String, bool, Result<String, String>),
    Load(String, String),
    /// A test, and how many of its checks failed.
    Test(DefId, usize),
    Image(usize),
    /// To an image, with the components or without. The old session gets a number.
    Go(usize, bool, usize),
    Switch(usize, usize),
}

pub struct Again {
    session: Session,
    packages: Packages,
    options: Options,
    /// Each with how many effects there were before it.
    steps: Vec<(usize, Step)>,
    effects: Arc<Mutex<Vec<Effect>>>,
    last: usize,
}

/// An image or branch with its number.
pub struct Numbered<T>(T, usize);

impl<T> Deref for Numbered<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl Deref for Again {
    type Target = Session;

    fn deref(&self) -> &Session {
        &self.session
    }
}

impl DerefMut for Again {
    fn deref_mut(&mut self) -> &mut Session {
        &mut self.session
    }
}

fn open(packages: &Packages, options: Options) -> Session {
    Session::with_options(Box::new(NoLoader), packages.clone(), options).unwrap()
}

/// Evaluates all forms of a text, until one fails.
pub fn eval(session: &mut Session, text: &str) -> Result<String, String> {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        let result = session.eval(&form).map(|found| found.typed());
        session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        last = result.map_err(|error: Error| error.render(&session.compiler.sources, false))?;
    }
    Ok(last)
}

#[allow(dead_code, reason = "not every test uses all of it")]
impl Again {
    pub fn new(packages: Packages) -> Self {
        let options = Options { checked: true, fault: None, names: false, naive: false };
        Self::with_options(packages, options)
    }

    pub fn with_options(packages: Packages, options: Options) -> Self {
        let mut session = open(&packages, options);
        session.record();
        let effects = Arc::new(Mutex::new(Vec::new()));
        let all = effects.clone();
        session.record_to(Box::new(move |effect| all.lock().unwrap().push(effect.clone())));
        Self { session, packages, options, steps: Vec::new(), effects, last: 0 }
    }

    fn place(&self) -> usize {
        self.effects.lock().unwrap().len()
    }

    fn number(&mut self) -> usize {
        self.last += 1;
        self.last
    }

    pub fn eval(&mut self, text: &str) -> Result<String, String> {
        let place = self.place();
        let keeps_last = self.session.compiler.keep_last;
        let result = eval(&mut self.session, text);
        self.steps.push((place, Step::Eval(text.to_owned(), keeps_last, result.clone())));
        result
    }

    pub fn load_file(&mut self, file: &str, text: &str) -> Result<(), Error> {
        self.steps.push((self.place(), Step::Load(file.to_owned(), text.to_owned())));
        self.session.load_file(file, text).map(drop)
    }

    /// Returns how many checks failed.
    pub fn run_test(&mut self, id: DefId) -> usize {
        let place = self.place();
        let failed = self.session.run_test(id).len();
        self.steps.push((place, Step::Test(id, failed)));
        failed
    }

    pub fn image(&mut self) -> Numbered<Image> {
        let (place, number) = (self.place(), self.number());
        self.steps.push((place, Step::Image(number)));
        Numbered(self.session.image(), number)
    }

    pub fn go_to(&mut self, image: &Numbered<Image>) -> wasmtime::Result<Numbered<Branch>> {
        let (place, number) = (self.place(), self.number());
        self.steps.push((place, Step::Go(image.1, false, number)));
        Ok(Numbered(self.session.go_to(image)?, number))
    }

    pub fn go_back(
        &mut self,
        image: &Numbered<Image>,
    ) -> wasmtime::Result<(Numbered<Branch>, Open)> {
        let (place, number) = (self.place(), self.number());
        self.steps.push((place, Step::Go(image.1, true, number)));
        let (branch, open) = self.session.go_back(image)?;
        Ok((Numbered(branch, number), open))
    }

    pub fn switch(&mut self, branch: Numbered<Branch>) -> Numbered<Branch> {
        let (place, number) = (self.place(), self.number());
        self.steps.push((place, Step::Switch(branch.1, number)));
        Numbered(self.session.switch(branch.0), number)
    }

    fn replay(&mut self) {
        // As it is in files.
        let text = serde_json::to_string(&*self.effects.lock().unwrap()).unwrap();
        let effects: Vec<Effect> = serde_json::from_str(&text).unwrap();
        let end = effects.len();
        let mut session = open(&self.packages, self.options);
        session.replay(effects.into_iter().enumerate().collect::<VecDeque<_>>());
        let places: Vec<_> =
            self.steps.iter().map(|(place, _)| *place).skip(1).chain([end]).collect();
        let (mut images, mut branches) = (HashMap::new(), HashMap::new());
        let go_on = |session: &mut Session, end| {
            while session.next_place().is_some_and(|place| place < end) {
                assert!(session.go_on(end), "{:?}", session.end_replay());
            }
        };
        for ((start, step), end) in self.steps.iter().zip(places) {
            go_on(&mut session, *start);
            session.allow(end);
            match step {
                Step::Eval(text, keeps_last, known) => {
                    session.compiler.keep_last = *keeps_last;
                    let found = eval(&mut session, text);
                    if found != *known {
                        let problem = session.end_replay();
                        panic!("a replay of {text}: {found:?} and not {known:?}: {problem:?}");
                    }
                }
                Step::Load(file, text) => drop(session.load_file(file, text)),
                Step::Test(id, failed) => assert_eq!(session.run_test(*id).len(), *failed),
                Step::Image(number) => _ = images.insert(*number, session.image()),
                Step::Go(image, with_components, number) => {
                    let image = &images[image];
                    let old = match with_components {
                        true => session.go_back(image).unwrap().0,
                        false => session.go_to(image).unwrap(),
                    };
                    branches.insert(*number, old);
                }
                Step::Switch(to, number) => {
                    let old = session.switch(branches.remove(to).unwrap());
                    branches.insert(*number, old);
                }
            }
            session.check_memory().unwrap();
        }
        go_on(&mut session, end);
        assert_eq!(session.end_replay(), None, "the replay isn't the same");
    }
}

impl Drop for Again {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            self.replay();
        }
    }
}
