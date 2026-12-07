"""Checks for the README, sections 6.4 to 6.8: arrays below (0,0,0)(1,1,1)(2,2,2).

BM4 is implemented directly from its definition (parents, ancestors,
expansion).  Rows are numbered from 0; row 2 is the bottom row of a
3-row array.  Run with: python3 -I bottom_row_checks.py
"""


def parents(A):
    """par[k][i] is the row-k parent of column i; anc[k][i] its row-k ancestors."""
    L = len(A)
    R = len(A[0]) if A else 0
    par = [[None] * L for _ in range(R)]
    anc = [[set() for _ in range(L)] for _ in range(R)]
    for k in range(R):
        for i in range(L):
            if k == 0:
                cand = [j for j in range(i) if A[j][0] < A[i][0]]
            else:
                cand = [j for j in anc[k - 1][i] if A[j][k] < A[i][k]]
            p = max(cand) if cand else None
            par[k][i] = p
            if p is not None:
                anc[k][i] = {p} | anc[k][p]
    return par, anc


def trim(A):
    if not A:
        return A
    R = len(A[0])
    while R > 0 and all(c[R - 1] == 0 for c in A):
        R -= 1
    return [tuple(c[:R]) for c in A]


def expand(A, n):
    if not A:
        return A
    par, anc = parents(A)
    c = len(A) - 1
    R = len(A[0])
    rows = [k for k in range(R) if par[k][c] is not None]
    if not rows:
        return trim(A[:c])
    m0 = max(rows)
    p = par[m0][c]
    delta = [A[c][k] - A[p][k] for k in range(R)]
    out = list(A[:p])
    for q in range(n + 1):
        for u, col in enumerate(A[p:c]):
            new = list(col)
            for k in range(m0):
                if u == 0 or p in anc[k][p + u]:
                    new[k] += q * delta[k]
            out.append(tuple(new))
    return trim(out)


def pad3(A):
    """Restore bottom rows removed by trim, so that every array has 3 rows."""
    return [tuple(c) + (0,) * (3 - len(c)) for c in A]


S = [(0, 0, 0), (1, 1, 1), (2, 2, 2)]


def descendants(depth=7, max_len=14):
    """Arrays reached from S[0..3] by up to `depth` expansions with indices 0..2."""
    seen = set()
    frontier = [tuple(expand(S, n)) for n in range(4)]
    for _ in range(depth):
        nxt = []
        for A in frontier:
            if A in seen:
                continue
            seen.add(A)
            if A and len(A[0]) == 3:
                yield list(A)
            for k in range(3):
                B = tuple(expand(list(A), k))
                if B != A and len(B) <= max_len:
                    nxt.append(B)
        frontier = nxt


def check_structure(arrays):
    """Fact 2: bottom row in {0,1}; a column has a row-2 parent iff its bottom
    value is 1; at most one row-2 ancestor; the expansion row m0 of the last
    column is 2 iff its bottom value is 1."""
    bad = 0
    for A in arrays:
        par, anc = parents(A)
        c = len(A) - 1
        for i, col in enumerate(A):
            if col[2] > 1 or len(anc[2][i]) > 1:
                bad += 1
            if (col[2] == 1) != (par[2][i] is not None):
                bad += 1
        rows = [k for k in range(3) if par[k][c] is not None]
        m0 = max(rows) if rows else None
        if (A[c][2] == 1) != (m0 == 2):
            bad += 1
    return len(arrays), bad


def check_pattern():
    """Fact 3: S[t][n] is one row-1 chain whose bottom row is (0 1^t)^(n+1)."""
    bad = 0
    for t in range(4):
        for n in range(4):
            E = pad3(expand(expand(S, t), n))
            par, _ = parents(E)
            chain = all(par[1][i] == i - 1 for i in range(1, len(E)))
            bottoms = ''.join(str(c[2]) for c in E)
            if not chain or bottoms != ('0' + '1' * t) * (n + 1):
                bad += 1
    return 16, bad


def check_call(arrays):
    """Fact 4 (i): the last column a has bottom 1 and row-2 parent c.  After an
    expansion with index n >= 1, the copy of c at position a has bottom 0; it
    keeps every row-0 and row-1 ancestor of a, and c with its row-1 ancestors."""
    cases = bad = 0
    for A in arrays:
        par, anc = parents(A)
        a = len(A) - 1
        if A[a][2] != 1:
            continue
        c = par[2][a]
        for n in (1, 2):
            E = pad3(expand(A, n)[:a + 1])
            _, aE = parents(E)
            ok = (E[a][2] == 0 and all(anc[k][a] <= aE[k][a] for k in (0, 1))
                  and c in aE[1][a] and anc[1][c] <= aE[1][a])
            cases += 1
            bad += not ok
    return cases, bad


def check_region(arrays):
    """Fact 4 (ii): the last column a has bottom 0; its row-1 parent b has
    bottom 1 and row-2 parent c; no column of [b, a) has bottom 0.  Then every
    new column of A[n] has bottom 1 and row-2 parent c."""
    cases = bad = 0
    for A in arrays:
        par, _ = parents(A)
        a = len(A) - 1
        b = par[1][a]
        if A[a][2] != 0 or b is None or A[b][2] != 1:
            continue
        if any(A[i][2] == 0 for i in range(b, a)):
            continue
        c = par[2][b]
        for n in (1, 2, 3):
            E = pad3(expand(A, n))
            pE, _ = parents(E)
            ok = all(E[i][2] == 1 and pE[2][i] == c for i in range(a, len(E)))
            cases += 1
            bad += not ok
    return cases, bad


def check_open(arrays):
    """Fact 4 (iii): the last column a has bottom 0 and row-1 parent b; a column
    t with b < t < a has bottom 1, b as a row-1 ancestor, and row-2 parent
    p >= b.  In A[1] the copy of t (at t + a - b) has row-2 parent the copy of p."""
    cases = bad = 0
    for A in arrays:
        par, anc = parents(A)
        a = len(A) - 1
        b = par[1][a]
        if A[a][2] != 0 or b is None:
            continue
        for t in range(b + 1, a):
            p = par[2][t]
            if A[t][2] != 1 or b not in anc[1][t] or p is None or p < b:
                continue
            tt, pp = a + (t - b), a + (p - b)
            E = pad3(expand(A, 1)[:tt + 1])
            pE, _ = parents(E)
            cases += 1
            bad += not (E[tt][2] == 1 and pE[2][tt] == pp and E[pp][2] == 0)
    return cases, bad


def check_rank1_flow():
    """Fact 5 (section 6.5): a column x made in the row-1 subtree of a newer
    record c2 reaches, as a row-0 ancestor, a column a whose row-2 parent c is
    older than c2.  The call of c from a keeps x (fact 4 (i)).  The example is
    reached from S by the expansions below."""
    path = [1, 2, 2, 1, 1, 0, 1, 0, 0]
    A = S
    for k in path:
        A = expand(A, k)
    A = pad3(A)
    target = [(0, 0, 0), (1, 1, 1), (2, 2, 0), (3, 3, 1), (4, 4, 0), (5, 5, 0), (6, 3, 1)]
    a, c, c2, x = 6, 2, 4, 5
    par, anc = parents(A)
    ok = (A == target and A[a][2] == 1 and par[2][a] == c and A[c2][2] == 0
          and c2 not in anc[1][a] and c2 in anc[1][x] and x in anc[0][a])
    E = pad3(expand(A, 1)[:a + 1])
    _, aE = parents(E)
    ok = ok and x in aE[0][a]
    return 1, int(not ok)


def pair_descendants(depth=8, max_len=14):
    """2-row arrays reached from (0,0)(1,1)(2,2), padded to 2 rows."""
    P = [(0, 0), (1, 1), (2, 2)]
    seen = set()
    frontier = [tuple(expand(P, n)) for n in range(4)]
    for _ in range(depth):
        nxt = []
        for A in frontier:
            if A in seen:
                continue
            seen.add(A)
            if A:
                yield [tuple(c) + (0,) * (2 - len(c)) for c in A]
            for k in range(3):
                B = tuple(expand(list(A), k))
                if B != A and len(B) <= max_len:
                    nxt.append(B)
        frontier = nxt


def check_pair():
    """Fact 6 (section 6.5): below (0,0)(1,1)(2,2), the row-1 parent of a
    column with row-1 value 1 is the newest column with row-1 value 0 on its
    row-0 chain.  So nothing made under a newer record reaches an older one."""
    cases = bad = 0
    for A in pair_descendants():
        par, anc = parents(A)
        for i, col in enumerate(A):
            if col[1] > 1:
                bad += 1
            if col[1] == 1:
                cases += 1
                bad += par[1][i] != max(j for j in anc[0][i] if A[j][1] == 0)
    return cases, bad


def truncate(A, length):
    """Expansions with index 0 delete the last column; repeat them."""
    while len(A) > length:
        A = pad3(expand(A, 0))
    return A


def down_move(A):
    """Last column a with bottom 0 and row-1 parent b: A[1] cut after a."""
    return truncate(pad3(expand(A, 1)), len(A))


def up_move(A, e):
    """Last column a with bottom 1 and row-2 parent c: A[1] cut at the copy of e."""
    par, _ = parents(A)
    a = len(A) - 1
    c = par[2][a]
    return truncate(pad3(expand(A, 1)), a + (e - c) + 1)


def check_down(arrays):
    """Fact 7 (section 6.6): if the last column a has bottom 0 and row-1 parent
    b, then A[1] cut after a is A with a replaced by (a0, b1, b2).  The new last
    column has the row-0 ancestors of a and the row-1 ancestors and row-2 parent
    of b."""
    cases = bad = 0
    for A in arrays:
        par, anc = parents(A)
        a = len(A) - 1
        b = par[1][a]
        if A[a][2] != 0 or b is None:
            continue
        E = down_move(A)
        pE, aE = parents(E)
        ok = (E[:a] == A[:a] and E[a] == (A[a][0], A[b][1], A[b][2])
              and aE[0][a] == anc[0][a] and aE[1][a] == anc[1][b]
              and pE[2][a] == par[2][b])
        cases += 1
        bad += not ok
    return cases, bad


def check_up(arrays):
    """Fact 8 (section 6.6): the last column a has bottom 1 and row-2 parent c.
    Take e with c <= e < a such that e = c or c is a row-1 ancestor of e.  Cut
    A[1] at the copy e' of e (position a + e - c).  Then e' has every row-0 and
    row-1 ancestor of a; for k = 0, 1, 2 it has the copy of every row-k ancestor
    y >= c of e; its bottom value is that of e; its row-2 parent is the copy of
    the row-2 parent of e."""
    cases = bad = 0
    for A in arrays:
        par, anc = parents(A)
        a = len(A) - 1
        if A[a][2] != 1:
            continue
        c = par[2][a]
        for e in range(c, a):
            if e != c and c not in anc[1][e]:
                continue
            E = up_move(A, e)
            m = len(E) - 1
            pE, aE = parents(E)
            ok = (E[:a] == A[:a] and m == a + (e - c) and E[m][2] == A[e][2]
                  and all(anc[k][a] <= aE[k][m] for k in (0, 1))
                  and all(a + (y - c) in aE[k][m]
                          for k in (0, 1, 2) for y in anc[k][e] if y >= c))
            pe = par[2][e]
            ok = ok and pE[2][m] == (None if pe is None else a + (pe - c))
            cases += 1
            bad += not ok
    return cases, bad


def convert(A):
    """Last column a with bottom 1: A[1] cut after a turns a into (a0, a1, 0)."""
    return truncate(pad3(expand(A, 1)), len(A))


def check_round_trip():
    """Fact 9 (section 6.6): a round trip from S[2][1].  The records are column 0
    (old) and column 3 (new); column 4 is a value in the region of column 3.
    Go down into the region of column 0 keeping column 4 on row 0, make a new
    column y there, and go up to the copy of column 4."""
    A = pad3(expand(expand(S, 2), 1))
    ok = A == [(0, 0, 0), (1, 1, 1), (2, 2, 1), (3, 3, 0), (4, 4, 1), (5, 5, 1)]
    for step in (convert, down_move, convert, down_move, down_move):
        A = step(A)
    par, anc = parents(A)
    ok = ok and A[5] == (5, 2, 1) and par[2][5] == 0 and par[0][5] == 4
    A = convert(A)                       # (5,2,1) -> (5,2,0)
    A = truncate(pad3(expand(A, 1)), 7)  # -> (5,1,1)(6,2,1): y = column 5
    par, anc = parents(A)
    y = 5
    ok = ok and A[5:] == [(5, 1, 1), (6, 2, 1)] and par[2][6] == 0
    ok = ok and y in anc[1][6] and 4 in anc[0][6]
    A = up_move(A, 4)
    par, anc = parents(A)
    m = len(A) - 1
    ok = ok and m == 10 and A[9] == (9, 5, 0) and A[10] == (10, 6, 1)
    ok = ok and par[2][m] == 9 and y in anc[1][m] and 4 in anc[0][m]
    return 1, int(not ok)


def travel(A, e):
    """Section 6.7: reach the context of an earlier column e from the last
    column a.  Go down (fact 7, with convert first when the bottom value is 1)
    until either the down move was taken over e itself, or the last column x
    can be expanded over an ancestor r of e: its row-2 parent (x has bottom 1,
    fact 8) or its row-1 parent (x has bottom 0).  In the second case cut A[1]
    at the copy of e.  Returns (kind, r, result) or None if no move applies."""
    _, anc = parents(A)
    for _ in range(4 * len(A) + 4):
        par, _ = parents(A)
        x = len(A) - 1
        if A[x][2] == 1:
            r = par[2][x]
            if r == e or (r < e and r in anc[1][e]):
                return 'row-2 up', r, up_move(A, e)
            A = convert(A)
            continue
        b = par[1][x]
        if b is None:
            return None
        if b < e and b in anc[1][e]:
            return 'row-1 up', b, truncate(pad3(expand(A, 1)), x + (e - b) + 1)
        A = down_move(A)
        if b == e:
            return 'down', e, A
    return None


def check_travel(arrays):
    """Fact 10 (section 6.7): let a be the last column and e < a a column in
    the same row-1 tree as a.  The travel reaches a last column e' that has
    every row-0 ancestor of a and the context of e: after 'down', e' is
    (a0, e1, e2) with the row-1 ancestors and row-2 parent of e; after an up
    over r, e' is at a + e - r, has the copy of every row-k ancestor y >= r of
    e, every row-k ancestor y < r of e itself, and r itself: on row 1 after a
    row-2 up, on row 0 after a row-1 up.  Columns in a different row-1 tree
    are not reached."""
    cases = bad = 0
    for A in arrays:
        par, anc = parents(A)
        a = len(A) - 1
        root = [min(anc[1][x] | {x}) for x in range(a + 1)]
        for e in range(a):
            res = travel(A, e)
            if root[e] != root[a]:
                bad += res is not None
                continue
            cases += 1
            if res is None:
                bad += 1
                continue
            kind, r, E = res
            pE, aE = parents(E)
            m = len(E) - 1
            ok = E[:a] == A[:a] and anc[0][a] <= aE[0][m]
            if kind == 'down':
                ok = (ok and m == a and E[m][1:] == A[e][1:]
                      and aE[1][m] == anc[1][e] and pE[2][m] == par[2][e])
            else:
                keep = 1 if kind == 'row-2 up' else 0
                ok = (ok and m == a + (e - r) and E[m][2] == A[e][2] and r in aE[keep][m]
                      and all(a + (y - r) in aE[k][m] if y >= r else y in aE[k][m]
                              for k in (0, 1, 2) for y in anc[k][e]))
            bad += not ok
    return cases, bad



# ---------- section 6.8: the room left by S(H,1)[t] ----------
S2 = [(0, 0), (1, 1), (2, 2)]


def padh(A, h):
    return [tuple(c) + (0,) * (h - len(c)) for c in A]


def descendants_from(start, h, depth=6, max_len=16):
    """h-row arrays reached from `start` by up to `depth` expansions with indices 0..3."""
    seen = set()
    frontier = [tuple(padh(start, h))]
    for _ in range(depth):
        nxt = []
        for A in frontier:
            if A in seen:
                continue
            seen.add(A)
            yield list(A)
            for k in range(4):
                B = expand(list(A), k)
                if B and len(B[0]) == h and len(B) <= max_len and tuple(B) != A:
                    nxt.append(tuple(B))
        frontier = nxt


def region_depths(A, h):
    """Top row h-1, chain row h-2.  For each record c (top value 0) whose region is not
    empty: the largest number of chain-row ancestors (inclusive) after c of a column in
    the region of c."""
    par, anc = parents(A)
    top, ch = h - 1, h - 2
    R = {}
    for x in range(len(A)):
        if A[x][top] == 1:
            c = par[top][x]
            R[c] = max(R.get(c, 0), len({y for y in anc[ch][x] | {x} if y > c}))
    return R


def check_lift():
    """S(2,1)[t][n] is (a, b) -> (a, a, b) applied to S(1,1)[t][n]."""
    cases = bad = 0
    for t in range(5):
        for n in range(5):
            A = pad3(expand(expand(S, t), n))
            B = padh(expand(expand(S2, t), n), 2)
            cases += 1
            bad += not (A == [(a, a, b) for a, b in B])
    return cases, bad


def check_region_depth():
    """Below S(H,1)[t] (H = 1, 2): every region has depth <= t+1, no expansion raises
    the largest region depth, and S(H,1)[t][n] stacks n+1 records of depth t."""
    cases = bad = 0
    for h, seed in ((3, S), (2, S2)):
        for t in range(1, 4):
            for A in descendants_from(expand(seed, t), h):
                m = max(region_depths(A, h).values(), default=0)
                bad += m > t + 1
                for k in range(4):
                    B = expand(A, k)
                    if not B or len(B[0]) != h:
                        continue
                    cases += 1
                    bad += max(region_depths(B, h).values(), default=0) > m
            for n in range(1, 5):
                A = padh(expand(expand(seed, t), n), h)
                par, anc = parents(A)
                a = len(A) - 1
                stack = [y for y in sorted(anc[h - 2][a] | {a}) if A[y][h - 1] == 0]
                cases += 1
                bad += not (len(stack) == n + 1
                            and all(region_depths(A, h)[c] == t for c in stack))
    return cases, bad


def check_refresh():
    """From S(2,1)[t][n]: calling the newest record gives regions of depth t-1; after
    2t+1 moves down to the region of the previous record, calling it gives depth t."""
    cases = bad = 0
    for t in range(1, 5):
        for n in range(1, 4):
            A = pad3(expand(expand(S, t), n))
            a = len(A) - 1
            stack = [x for x in range(len(A)) if A[x][2] == 0]
            newest = [d for c, d in region_depths(pad3(expand(A, 2)), 3).items() if c >= a]
            C, steps = A, 0
            while True:
                par, _ = parents(C)
                x = len(C) - 1
                if C[x][2] == 1 and par[2][x] == stack[-2]:
                    break
                C = convert(C) if C[x][2] == 1 else down_move(C)
                steps += 1
            older = [d for c, d in region_depths(pad3(expand(C, 2)), 3).items()
                     if c >= len(C) - 1]
            cases += 1
            bad += not (max(newest, default=0) == t - 1 and steps == 2 * t + 1
                        and max(older) == t)
    return cases, bad


if __name__ == '__main__':
    arrays = list(descendants())
    for name, (cases, bad) in [
        ('fact 2 (structure)', check_structure(arrays)),
        ('fact 3 (pattern of S[t][n])', check_pattern()),
        ('fact 4 (i) (row-2 call)', check_call(arrays)),
        ('fact 4 (ii) (allocation in a region)', check_region(arrays)),
        ('fact 4 (iii) (opening at row 1)', check_open(arrays)),
        ('fact 5 (row-0 flow to an older record)', check_rank1_flow()),
        ('fact 6 (pairs below (0,0)(1,1)(2,2))', check_pair()),
        ('fact 7 (down move)', check_down(arrays)),
        ('fact 8 (up move)', check_up(arrays)),
        ('fact 9 (round trip)', check_round_trip()),
        ('fact 10 (travel)', check_travel(arrays)),
        ('fact 11 (S(2,1)[t][n] is a lift of S(1,1)[t][n])', check_lift()),
        ('fact 12 (region depth)', check_region_depth()),
        ('fact 13 (refresh through an older record)', check_refresh()),
    ]:
        print(f'{name}: {cases} cases, {bad} failures')
