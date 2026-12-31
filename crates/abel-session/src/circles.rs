//! Finds circles of references.

/// The groups of nodes that all lead to each other, given what each node refers to. A node
/// alone is one if it refers to itself.
pub fn find(parts: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const NEW: usize = usize::MAX;
    // This is Tarjan's algorithm, without recursion because chains can be long. `lowest` is the
    // earliest node on the path that a node leads back to, by the order in which they were met.
    let (mut order, mut lowest) = (vec![NEW; parts.len()], vec![0; parts.len()]);
    let mut is_open = vec![false; parts.len()];
    let (mut met, mut open, mut all) = (0, Vec::new(), Vec::new());
    for start in 0..parts.len() {
        if order[start] != NEW {
            continue;
        }
        let mut path = vec![(start, 0)];
        while let Some((node, next)) = path.last_mut() {
            let node = *node;
            if *next == 0 {
                (order[node], lowest[node], is_open[node]) = (met, met, true);
                met += 1;
                open.push(node);
            }
            if let Some(part) = parts[node].get(*next).copied() {
                *next += 1;
                if order[part] == NEW {
                    path.push((part, 0));
                } else if is_open[part] {
                    lowest[node] = lowest[node].min(order[part]);
                }
                continue;
            }
            path.pop();
            if let Some((above, _)) = path.last() {
                lowest[*above] = lowest[*above].min(lowest[node]);
            }
            if lowest[node] == order[node] {
                let first = open.iter().rposition(|other| *other == node).unwrap();
                let group = open.split_off(first);
                group.iter().for_each(|node| is_open[*node] = false);
                if group.len() > 1 || parts[node].contains(&node) {
                    all.push(group);
                }
            }
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::find;

    #[test]
    fn circles_are_found() {
        let found = |parts: &[&[usize]]| {
            let parts: Vec<_> = parts.iter().map(|part| part.to_vec()).collect();
            let mut all = find(&parts);
            all.iter_mut().for_each(|group| group.sort());
            all.sort();
            all
        };
        assert!(found(&[&[1, 2], &[2], &[]]).is_empty());
        assert_eq!(found(&[&[0]]), [[0]]);
        assert_eq!(found(&[&[1], &[2], &[1, 3], &[]]), [[1, 2]]);
        assert_eq!(found(&[&[1], &[0, 2], &[3], &[4, 2], &[]]), [[0, 1], [2, 3]]);
        assert_eq!(found(&[&[1, 1], &[2, 0], &[0]]), [[0, 1, 2]]);
        let long: Vec<_> = (0..200_000).map(|i| vec![(i + 1) % 200_000]).collect();
        assert_eq!(find(&long)[0].len(), 200_000);
    }
}
