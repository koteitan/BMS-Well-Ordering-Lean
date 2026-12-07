"""Checks for the README, sections 6.4 to 6.11: arrays below (0,0,0)(1,1,1)(2,2,2).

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



# ---------- section 6.9: depth is copied, and reserve pairs in row 1 ----------

def column_depths(A, h):
    """Depth of each column x whose top value is 1: x and its chain-row ancestors after
    the record c (the top-row parent of x)."""
    par, anc = parents(A)
    top, ch = h - 1, h - 2
    return {x: len({y for y in anc[ch][x] | {x} if y > par[top][x]})
            for x in range(len(A)) if A[x][top] == 1}


def check_local_depth():
    """Expansion creates no depth: every column created by an expansion (at or after the
    position of the last column) is no deeper than the deepest column before the last."""
    cases = bad = 0
    pools = ((3, list(descendants())),
             (2, [A for t in range(1, 4) for A in descendants_from(expand(S2, t), 2)]))
    for h, arrays in pools:
        for A in arrays:
            A = padh(A, h)
            a = len(A) - 1
            before = max((d for x, d in column_depths(A, h).items() if x < a), default=0)
            for k in range(4):
                B = expand(A, k)
                if not B or len(B[0]) != h:
                    continue
                cases += 1
                new = max((d for x, d in column_depths(padh(B, h), h).items() if x >= a),
                          default=0)
                bad += new > before
    return cases, bad



def depth_pools():
    """The arrays used for facts 14 and 15: (number of rows, arrays)."""
    return ((3, [padh(A, 3) for A in descendants()]),
            (2, [padh(A, 2) for t in range(1, 4) for A in descendants_from(expand(S2, t), 2)]))


def check_copy_depth():
    """Every column created by an expansion copies a column x of the bad part [p, a)
    (p is the bad root, a the last column).  The copy has the top value of x.  If x is in
    the region of a record r, the copy is in the region of r (when r < p) or of the copy of
    r in the same block (when r >= p), and has the depth of x."""
    cases = bad = 0
    for h, arrays in depth_pools():
        top = h - 1
        for A in arrays:
            a = len(A) - 1
            par, _ = parents(A)
            rows = [k for k in range(h) if par[k][a] is not None]
            if not rows:
                continue
            p = par[max(rows)][a]
            L = a - p
            dA = column_depths(A, h)
            for k in range(1, 4):
                B = expand(A, k)
                if not B or len(B[0]) != h:
                    continue
                B = padh(B, h)
                pB, _ = parents(B)
                dB = column_depths(B, h)
                for i in range(a, len(B)):
                    x = p + (i - p) % L
                    cases += 1
                    ok = B[i][top] == A[x][top]
                    if ok and A[x][top] == 1:
                        r = par[top][x]
                        want = r if r < p else r + (i - x)
                        ok = pB[top][i] == want and dB[i] == dA[x]
                    bad += not ok
    return cases, bad


def check_up_restores():
    """The up move to e (fact 8) with e in a region: the new last column e' has the depth
    of e, and the other columns of its region have the depths of the columns before e in
    the region of the record of e.  So the region is as it was when e was the last column."""
    cases = bad = 0
    arrays = list(descendants()) + [padh(A, 3) for t in range(1, 4)
                                    for A in descendants_from(expand(S, t), 3)]
    for A in arrays:
        A = pad3(A)
        par, anc = parents(A)
        a = len(A) - 1
        if A[a][2] != 1:
            continue
        c = par[2][a]
        dA = column_depths(A, 3)
        for e in range(c + 1, a):
            if c not in anc[1][e] or A[e][2] != 1:
                continue
            E = up_move(A, e)
            m = len(E) - 1
            pE, _ = parents(E)
            dE = column_depths(E, 3)
            r = par[2][e]
            before = sorted(dA[y] for y in range(e) if A[y][2] == 1 and par[2][y] == r)
            after = sorted(dE[y] for y in range(m) if E[y][2] == 1 and pE[2][y] == pE[2][m])
            cases += 1
            bad += not (dE[m] == dA[e] and before == after)
    return cases, bad



def capacities(A, h):
    """For each record r (top value 0) other than the last column: the largest depth of a
    column in the region of r other than the last column (0 if there is none)."""
    par, _ = parents(A)
    top, last = h - 1, len(A) - 1
    d = column_depths(A, h)
    cap = {r: 0 for r in range(last) if A[r][top] == 0}
    for x, v in d.items():
        if x != last:
            cap[par[top][x]] = max(cap[par[top][x]], v)
    return cap


def check_capacity():
    """Expansion keeps the capacity of every record (fact 15 and the persistence of the
    columns before the last).  A record r < a keeps its capacity.  A copy of a record r0
    of the bad part has the capacity of r0, except in the last block, where it may be one
    less (the copy of a-1 is the new last column and is not counted)."""
    cases = bad = 0
    for h, arrays in depth_pools():
        top = h - 1
        for A in arrays:
            a = len(A) - 1
            par, _ = parents(A)
            rows = [k for k in range(h) if par[k][a] is not None]
            if not rows:
                continue
            p = par[max(rows)][a]
            L = a - p
            capA = capacities(A, h)
            for k in range(1, 4):
                B = expand(A, k)
                if not B or len(B[0]) != h:
                    continue
                B = padh(B, h)
                capB = capacities(B, h)
                last_block = a + (k - 1) * L
                for r, v in capB.items():
                    cases += 1
                    if r < a:
                        bad += v != capA[r]
                    else:
                        want = capA[p + (r - p) % L]
                        bad += not (v == want or (r >= last_block and v == want - 1))
    return cases, bad



def slack(A, h, x):
    """Slack of a column x in the region of a record c: the largest depth of a column of
    the region of c before x (0 if there is none), minus the depth of x."""
    par, _ = parents(A)
    top = h - 1
    d = column_depths(A, h)
    c = par[top][x]
    return max((d[y] for y in range(x) if y in d and par[top][y] == c), default=0) - d[x]


def check_initial_slack():
    """From S(2,1)[t]: alternating 'bottom to 0' (convert) and the down move 2t times gives
    a last column of depth 1 in the region of column 0, with slack t-1.  Each pair raises
    the slack by 1, starting from slack -1."""
    cases = bad = 0
    for t in range(1, 5):
        A = pad3(expand(S, t))
        slacks = [slack(A, 3, len(A) - 1)]
        for _ in range(t):
            A = down_move(convert(A))
            slacks.append(slack(A, 3, len(A) - 1))
        par, _ = parents(A)
        x = len(A) - 1
        cases += 1
        bad += not (column_depths(A, 3)[x] == 1 and par[2][x] == 0
                    and slacks == list(range(-1, t)))
    return cases, bad



def prepared(t, n):
    """From S(2,1)[t]: go down to depth 2, set the bottom value to 0, and expand with n."""
    A = pad3(expand(S, t))
    for _ in range(t - 1):
        A = down_move(convert(A))
    return pad3(expand(convert(A), n))


def check_prepared():
    """prepared(t, n) has one record, column 0, and the depths of its region are
    1, ..., t repeated n+1 times."""
    cases = bad = 0
    for t in range(2, 5):
        for n in range(1, 4):
            A = prepared(t, n)
            par, _ = parents(A)
            d = column_depths(A, 3)
            cases += 1
            bad += not ([x for x in range(len(A)) if A[x][2] == 0] == [0]
                        and [d[x] for x in sorted(d)] == list(range(1, t + 1)) * (n + 1)
                        and all(par[2][x] == 0 for x in d))
    return cases, bad


def allocate(A):
    """The up move to e+1, where e is the latest column of depth 1 in the region of the
    record c of the last column a whose row-1 child e+1 (depth 2, same region) is before
    a.  Returns the new array and the copy of e (the new value), or None."""
    par, _ = parents(A)
    a = len(A) - 1
    c = par[2][a]
    d = column_depths(A, 3)
    cand = [e for e in range(c + 1, a - 1)
            if d.get(e) == 1 and par[2][e] == c and d.get(e + 1) == 2
            and par[1][e + 1] == e and par[2][e + 1] == c]
    if not cand:
        return None
    e = cand[-1]
    return up_move(A, e + 1), a + (e - c)


def free_blocks(A, x):
    """Columns e < x of depth 1 in the region of the record of x whose depth-2 row-1 child
    is also before x: the number of further allocations that allocate() can make."""
    par, _ = parents(A)
    c = par[2][x]
    d = column_depths(A, 3)
    return sum(1 for e in range(c + 1, x - 1)
               if d.get(e) == 1 and par[2][e] == c and d.get(e + 1) == 2
               and par[1][e + 1] == e and par[2][e + 1] == c)


def check_reserve_example():
    """From prepared(t, 3) (t = 2, 3): two nested allocations and a call of the first value.
    Each allocation keeps the row-0 and row-1 ancestors of the last column, as ancestors
    of the new value and of the new last column, and lowers the free blocks by one.  The
    call (travel, fact 10) ends at the level of the first value, with its row-1 ancestors,
    row-2 parent, slack and free blocks, and keeps the row-0 ancestors."""
    cases = bad = 0
    for t in (2, 3):
        A = prepared(t, 3)
        a = len(A) - 1
        _, aA = parents(A)
        B, v1 = allocate(A)
        m = len(B) - 1
        pB, aB = parents(B)
        ok = (all(aA[k][a] <= aB[k][m] and aA[k][a] <= aB[k][v1] for k in (0, 1))
              and v1 in aB[1][m] and free_blocks(B, m) == free_blocks(A, a) - 1
              and free_blocks(B, v1) == free_blocks(A, a) - 1)
        C, v2 = allocate(B)
        m2 = len(C) - 1
        pC, aC = parents(C)
        ok = ok and all(aB[k][m] <= aC[k][m2] for k in (0, 1)) and {v1, v2} <= aC[1][m2]
        ok = ok and free_blocks(C, m2) == free_blocks(B, m) - 1
        kind, _, D = travel(C, v1)
        m3 = len(D) - 1
        pD, aD = parents(D)
        ok = ok and (kind == 'down' and aD[1][m3] == aC[1][v1] and pD[2][m3] == pC[2][v1]
                     and aC[0][m2] <= aD[0][m3] and slack(D, 3, m3) == slack(C, 3, v1)
                     and free_blocks(D, m3) == free_blocks(C, v1))
        cases += 1
        bad += not ok
    return cases, bad


# ---------- section 6.10: running programs on the reserve-pair construction ----------

def repeated_calls(t, n, k):
    """Fact 21: make h by allocate() from prepared(t, n); then call h by travel from the
    state after the previous call, with k allocations before each further call.  Returns
    the kinds and pivots of the calls that succeed, and for each of them whether the last
    column is afterwards in another row-1 tree than h; None if an allocation fails."""
    M = Machine(prepared(t, n), verify=(t == 2 and n == 1))
    h = M.alloc_batch(1)[0]
    moves, apart = [], []
    for _ in range(40):
        r = M.travel(h)
        if r is None:
            return moves, apart
        moves.append(r)
        apart.append(row1_tree_differs(M, h))
        for _ in range(k):
            if M.alloc_batch(1) is None:
                return None
    return None


def check_repeated_calls():
    """Fact 21: 3t+1 calls succeed (3t with one allocation between calls).  The last call
    is a row-1 up move with pivot column 0; it is the first call after which the last
    column is in another row-1 tree than h."""
    cases = bad = 0
    for t in (2, 3):
        for n in range(1, 5):
            for k in (0, 1):
                if k == 1 and n < 2:
                    continue
                r = repeated_calls(t, n, k)
                cases += 1
                bad += not (r is not None and len(r[0]) == 3 * t + 1 - k
                            and r[0][-1] == ('row-1 up', 0)
                            and r[1] == [False] * (len(r[0]) - 1) + [True])
    return cases, bad


class Stop(Exception):
    pass


class Machine:
    """The construction of section 6.9 as a machine for CPS programs.  Every expansion
    keeps the columns before the last one, so parents, depths and the source of each
    copied column are kept incrementally.  Values are referenced by their columns; when
    a call copies a segment, the captured values of the called value are taken at their
    copies (chain_map).  With verify=True, every expansion is compared with expand()."""

    def __init__(self, A, verify=False):
        self.A, self.par, self.depth, self.src = [], [[], [], []], [], []
        self.vals, self.ncalls, self.verify = {}, 0, verify
        self.compared = 0
        self.batches, self.moves = [], []
        self._extend(list(A), [None] * len(A))

    def _extend(self, cols, srcs):
        A, par = self.A, self.par
        for col, s in zip(cols, srcs):
            i = len(A)
            A.append(col)
            self.src.append(s)
            j = i - 1
            while j >= 0 and not A[j][0] < col[0]:
                j = par[0][j] if par[0][j] is not None else -1
            par[0].append(j if j >= 0 else None)
            for k in (1, 2):
                j = par[k - 1][i]
                while j is not None and not A[j][k] < col[k]:
                    j = par[k - 1][j]
                par[k].append(j)
            if col[2] == 1:
                c, cnt, j = par[2][i], 1, par[1][i]
                while j is not None and (c is None or j > c):
                    cnt += 1
                    j = par[1][j]
                self.depth.append(cnt)
            else:
                self.depth.append(None)

    def _cut(self, c):
        del self.A[c:], self.depth[c:], self.src[c:]
        for k in range(3):
            del self.par[k][c:]

    def is_anc(self, k, y, x):
        j = self.par[k][x]
        while j is not None and j > y:
            j = self.par[k][j]
        return j == y

    def expand_cut(self, index, length):
        """A[index] cut to `length` columns."""
        A, par = self.A, self.par
        c = len(A) - 1
        rows = [k for k in range(3) if par[k][c] is not None]
        if not rows:
            raise Stop('the last column has no parent')
        m0 = max(rows)
        p = par[m0][c]
        delta = [A[c][k] - A[p][k] for k in range(3)]
        L = c - p
        asc = [[False] * L for _ in range(3)]
        for k in range(m0):
            for u in range(L):
                q = par[k][p + u]
                asc[k][u] = u == 0 or (q is not None and q >= p and asc[k][q - p])
        cols, srcs = [], []
        q = 1
        while c + len(cols) < length:
            assert q <= index
            ev = (p, c, c + (q - 1) * L)   # y in [p, c) is copied to y - p + base
            for u in range(min(L, length - c - len(cols))):
                col = list(A[p + u])
                for k in range(m0):
                    if asc[k][u]:
                        col[k] += q * delta[k]
                cols.append(tuple(col))
                srcs.append((p + u, ev))
            q += 1
        if self.verify:
            assert pad3(expand(list(A), index))[:length] == A[:c] + cols
            self.compared += 1
        self._cut(c)
        self._extend(cols, srcs)

    def free_blocks(self, x):
        par, dep = self.par, self.depth
        c = par[2][x]
        return sum(1 for e in range((c if c is not None else -1) + 1, x - 1)
                   if dep[e] == 1 and par[2][e] == c and dep[e + 1] == 2
                   and par[1][e + 1] == e and par[2][e + 1] == c)

    def latest_pair(self):
        par, dep = self.par, self.depth
        a = len(self.A) - 1
        c = par[2][a]
        if c is None:
            return None
        for e in range(a - 2, c, -1):
            if (dep[e] == 1 and par[2][e] == c and dep[e + 1] == 2
                    and par[1][e + 1] == e and par[2][e + 1] == c):
                return a, c, e
        return None

    def alloc_batch(self, n):
        """n = 1 is allocate(); n > 1 is one up move with index n, whose copies B_1..B_n
        each contain a copy of e (the new values); the last column is the copy of e+1 in
        B_n."""
        r = self.latest_pair()
        if r is None:
            return None
        a, c, e = r
        L = a - c
        self.expand_cut(n, a + (n - 1) * L + (e + 1 - c) + 1)
        return [a + (q - 1) * L + (e - c) for q in range(1, n + 1)]

    def level(self, x):
        """The number of row-1 ancestors of column x."""
        n, j = 0, self.par[1][x]
        while j is not None:
            n, j = n + 1, self.par[1][j]
        return n

    def travel(self, e):
        """travel() of section 6.7, on the machine's array.  Successful moves are kept in
        self.moves as (kind, pivot)."""
        r = self._travel(e)
        if r is not None:
            self.moves.append(r)
        return r

    def _travel(self, e):
        for _ in range(4 * len(self.A) + 4):
            A, par = self.A, self.par
            x = len(A) - 1
            if A[x][2] == 1:
                r = par[2][x]
                if r is not None and (r == e or (r < e and self.is_anc(1, r, e))):
                    self.expand_cut(1, x + (e - r) + 1)
                    return 'row-2 up', r
                self.expand_cut(1, len(A))
                continue
            b = par[1][x]
            if b is None:
                return None
            if b < e and self.is_anc(1, b, e):
                self.expand_cut(1, x + (e - b) + 1)
                return 'row-1 up', b
            self.expand_cut(1, len(A))
            if b == e:
                return 'down', e
        return None

    def chain_map(self, base, top, y):
        evs, z = [], top
        while z != base:
            s = self.src[z]
            if s is None:
                raise Stop('not a copy')
            evs.append(s[1])
            z = s[0]
        for p, c, b in reversed(evs):
            if p <= y < c:
                y = y - p + b
        return y

    def _new(self, ctx, name, v, capt, params, body, packed=None):
        vid = len(self.vals)
        self.vals[vid] = dict(base=v, capt={x: ctx[x] for x in capt}, params=params,
                              body=body, grade=self.free_blocks(v), packed=packed)
        ctx[name] = (vid, v)

    def run(self, term, max_steps=20000, max_len=10 ** 6):
        """Terms: ('alloc', name, captured, params, body, cont), ('batch', items, cont),
        ('pack', name, marker, value, cont), ('unpack', token, k), ('call', f, args),
        ('halt', tag).  A batch item is (name, captured, params, body); item i may
        capture the earlier items.  Raises Stop with the reason when a step fails."""
        ctx = {}
        for _ in range(max_steps):
            if len(self.A) > max_len:
                raise Stop('length limit')
            op = term[0]
            if op == 'halt':
                return term[1]
            if op in ('alloc', 'pack', 'batch'):
                ctx = dict(ctx)
                if op == 'batch':
                    items, cont = term[1], term[2]
                else:
                    cont = term[-1]
                    if op == 'alloc':
                        items = [term[1:5]]
                    else:
                        items = [(term[1], [term[2], term[3]], [], ('halt', 'token'))]
                vs = self.alloc_batch(len(items))
                if vs is None:
                    raise Stop('no reserve pair')
                for (name, capt, params, body), v in zip(items, vs):
                    self._new(ctx, name, v, capt, params, body,
                              packed=term[3] if op == 'pack' else None)
                if op == 'batch':
                    self.batches.append(([self.vals[ctx[it[0]][0]]['grade'] for it in items],
                                         self.free_blocks(len(self.A) - 1)))
                term = cont
                continue
            if op == 'unpack':
                tid, tcol = ctx[term[1]]
                tv = self.vals[tid]
                gid, y = tv['capt'][tv['packed']]
                ctx = dict(ctx)
                ctx['_u'] = (gid, self.chain_map(tv['base'], tcol, y))
                term = ('call', term[2], ['_u'])
            _, f, args = term
            vid, col = ctx[f]
            val = self.vals[vid]
            if len(args) != len(val['params']):
                raise Stop('arity')
            if self.travel(col) is None:
                tree = row1_tree_differs(self, col)
                raise Stop('travel fails, target in another row-1 tree' if tree
                           else 'travel fails')
            self.ncalls += 1
            last = len(self.A) - 1
            new = {}
            for x, (gid, y) in val['capt'].items():
                y2 = self.chain_map(val['base'], last, y)
                if not self.is_anc(0, y2, last):
                    raise Stop('captured value not a row-0 ancestor')
                new[x] = (gid, y2)
            for p, x in zip(val['params'], args):
                new[p] = ctx[x]
            if self.free_blocks(last) != val['grade']:
                raise Stop('free blocks differ from the grade')
            ctx, term = new, val['body']
        raise Stop('step limit')


def row1_tree_differs(M, col):
    """Whether the last column of the machine and the column col have different row-1
    roots."""
    def root(x):
        while M.par[1][x] is not None:
            x = M.par[1][x]
        return x
    return root(len(M.A) - 1) != root(col)


def with_prelude(term):
    """h(y, k) = k(y); x is a token; cfin halts."""
    term = ('alloc', 'cfin', [], ['r'], ('halt', 'done'), term)
    term = ('alloc', 'x', [], [], ('halt', 'token'), term)
    return ('alloc', 'h', [], ['y', 'k'], ('call', 'k', ['y']), term)


def compose_program(N):
    """h^N(x): continuations k_{N-1}, ..., k_1 with k_i(r) = h(r, k_{i+1})."""
    nxt = lambda i: f'k{i+1}' if i + 1 < N else 'cfin'
    term = ('call', 'h', ['x', nxt(0)])
    for i in range(1, N):
        term = ('alloc', f'k{i}', ['h', nxt(i)], ['r'], ('call', 'h', ['r', nxt(i)]), term)
    return with_prelude(term)


TWICE = ('T', [], ['g', 'c'],
         ('alloc', 'gg', ['g'], ['x', 'k'],
          ('alloc', 'kk', ['g', 'k'], ['y'], ('call', 'g', ['y', 'k']), ('call', 'g', ['x', 'kk'])),
          ('call', 'c', ['gg'])))


def iterate_program(m, base_allocs, base):
    """g_0 = base, g_{i+1} = T(g_i) = g_i o g_i; then g_m(x, cfin)."""
    term = ('call', 'T', [base, 'c1']) if m else ('call', base, ['x', 'cfin'])
    if m:
        for i in range(1, m):
            term = ('alloc', f'c{i}', ['T', f'c{i+1}'], ['g'], ('call', 'T', ['g', f'c{i+1}']), term)
        term = ('alloc', f'c{m}', ['x', 'cfin'], ['g'], ('call', 'g', ['x', 'cfin']), term)
        term = ('alloc',) + TWICE + (term,)
    for a in reversed(base_allocs):
        term = ('alloc',) + a + (term,)
    return with_prelude(term)


def selfapp_program(J):
    """F_0 = T, F_{j+1} = T(F_j); then F_J(h)(x).  Not simply typed (T is applied to T)."""
    term = ('call', 'T', ['T', 'd1'])
    for j in range(1, J):
        term = ('alloc', f'd{j}', ['T', f'd{j+1}'], ['F'], ('call', 'T', ['F', f'd{j+1}']), term)
    term = ('alloc', f'd{J}', ['h', 'capp'], ['F'], ('call', 'F', ['h', 'capp']), term)
    term = ('alloc', 'capp', ['x', 'cfin'], ['g'], ('call', 'g', ['x', 'cfin']), term)
    return with_prelude(('alloc',) + TWICE + (term,))


# rnd(x, k): mk makes a value o in its own body and returns it; use calls o from
# another lineage.
CROSS = [('mk', [], ['c'], ('alloc', 'o', [], ['y', 'k'], ('call', 'k', ['y']), ('call', 'c', ['o']))),
         ('use', ['x'], ['o', 'k'], ('call', 'o', ['x', 'k'])),
         ('rnd', ['mk', 'use'], ['x', 'k'],
          ('alloc', 'c1', ['use', 'k'], ['o'], ('call', 'use', ['o', 'k']), ('call', 'mk', ['c1'])))]
# rnd(x, k): P packs a new value w into a token of the marker m; the continuation opens
# the token in another lineage and calls w.
TOKENS = [('m', [], [], ('halt', 'marker')),
          ('P', ['m'], ['c'], ('alloc', 'w', [], ['y', 'k2'], ('call', 'k2', ['y']),
                               ('pack', 'tok', 'm', 'w', ('call', 'c', ['tok'])))),
          ('rnd', ['P', 'x'], ['x0', 'k'],
           ('alloc', 'c1', ['k', 'x'], ['tok'],
            ('alloc', 'kk', ['k', 'x'], ['u'], ('call', 'u', ['x', 'k']), ('unpack', 'tok', 'kk')),
            ('call', 'P', ['c1'])))]


def induction_program(n):
    """The induction value of the guide, chapter 5, at n: one batch makes
    kappa_{n-1}, ..., kappa_0 with kappa_i(tok) = s(tok, kappa_{i+1}); s(tok, k) makes
    the next token and passes it to k."""
    nxt = lambda i: f'kap{i+1}' if i + 1 < n else 'kfin'
    items = [(f'kap{i}', ['s', nxt(i)], ['tok'], ('call', 's', ['tok', nxt(i)]))
             for i in range(n - 1, -1, -1)]
    term = ('batch', items, ('call', 'kap0', ['tok0']))
    term = ('alloc', 's', [], ['tok', 'k'],
            ('alloc', 'tok2', [], [], ('halt', 'token'), ('call', 'k', ['tok2'])), term)
    term = ('alloc', 'kfin', [], ['tok'], ('halt', 'done'), term)
    return ('alloc', 'tok0', [], [], ('halt', 'token'), term)


def hand_programs():
    """(label, start pairs n, program, compare with expand())."""
    out = [(f'compose N={N}', 6, compose_program(N), N <= 2) for N in range(1, 5)]
    out += [(f'twice m={m}', m + 5, iterate_program(m, [], 'h'), m == 1) for m in range(1, 5)]
    out += [(f'self-application J={J}', J + 7, selfapp_program(J), False) for J in (1, 2)]
    out += [(f'cross m={m}', m + 8, iterate_program(m, CROSS, 'rnd'), m == 0) for m in range(4)]
    out += [(f'tokens m={m}', m + 9, iterate_program(m, TOKENS, 'rnd'), m == 0) for m in range(4)]
    out += [(f'induction n={n}', 6, induction_program(n), n == 3) for n in (1, 2, 3, 5, 8)]
    return out


def check_hand_programs():
    """Fact 22: every program runs to its end on prepared(2, n).  Each call restores the
    free blocks to the grade of the value and finds every captured value, at its copy,
    as a row-0 ancestor of the new last column (run() raises Stop otherwise).  The
    batch gives all its values the same free blocks.  Some runs compare every expansion
    with expand()."""
    cases = bad = 0
    for _, n, prog, verify in hand_programs():
        M = Machine(prepared(2, n), verify=verify)
        cases += 1
        try:
            bad += M.run(prog) != 'done'
        except Stop:
            bad += 1
        if verify:
            bad += M.compared == 0
        bad += any(len(set(gs) | {g}) != 1 for gs, g in M.batches)
    return cases, bad


def rank(ty):
    return 0 if ty == 'b' else 1 + max([rank(s) for s in ty] + [0])


class RandomProgram:
    """Random CPS programs.  A type is 'b' (a token) or a tuple of argument types.
    Typed programs call a variable only with arguments of its argument types; untyped
    programs give every value two arguments and pass arbitrary variables."""

    def __init__(self, seed, typed, maxrank=4, budget=120):
        import random
        self.rng, self.typed, self.maxrank, self.budget, self.n = (
            random.Random(seed), typed, maxrank, budget, 0)

    def name(self):
        self.n += 1
        return f'v{self.n}'

    def rtype(self, r):
        if r == 0 or self.rng.random() < 0.3:
            return 'b'
        return tuple(self.rtype(r - 1) for _ in range(self.rng.randint(1, 2)))

    def program(self):
        return self.alloc([], 0, self.rtype(3))

    def term(self, env, depth):
        funs = [(x, ty) for x, ty in env if ty != 'b']
        self.budget -= 1
        if self.budget <= 0 or depth > 6:
            return self.call(env, funs, depth, False) if funs else ('halt', 'done')
        if funs and self.rng.random() < 0.5:
            return self.call(env, funs, depth, True)
        return self.alloc(env, depth, self.rtype(self.maxrank))

    def alloc(self, env, depth, ty, cont=None):
        if not self.typed:
            ty = ('u', 'u')
        x = self.name()
        capt = [y for y, _ in env if self.rng.random() < 0.6]
        if ty == 'b':
            params, body = [], ('halt', 'token')
        else:
            params = [self.name() for _ in ty]
            ptys = list(ty) if self.typed else [('u', 'u')] * len(ty)
            body = self.term([(y, s) for y, s in env if y in capt] + list(zip(params, ptys)),
                             depth + 1)
        env2 = env + [(x, ty)]
        return ('alloc', x, capt, params, body,
                self.term(env2, depth) if cont is None else cont(env2))

    def call(self, env, funs, depth, may_alloc):
        f, fty = self.rng.choice(funs)
        if not self.typed:
            return ('call', f, [self.rng.choice(env)[0] for _ in fty])
        args, missing = [], None
        for s in fty:
            cands = [y for y, u in env if u == s]
            if cands:
                args.append(self.rng.choice(cands))
            elif missing is None:
                missing = s
        if missing is None:
            return ('call', f, args)
        if not may_alloc:
            return ('halt', 'done')
        return self.alloc(env, depth, missing,
                          cont=lambda env2: self.call(env2, [(f, fty)], depth, True))


def random_runs(typed, t, n, seeds):
    out = []
    for seed in range(seeds):
        M = Machine(prepared(t, n))
        try:
            M.run(RandomProgram(seed, typed).program(), max_steps=3000, max_len=300000)
            out.append(('end', M.ncalls))
        except Stop as ex:
            out.append((str(ex), M.ncalls))
    return out


RANDOM_STATS = {}


def check_random_programs():
    """Fact 23: random simply typed programs stop only at an allocation with no reserve
    pair.  Random untyped programs stop at a call whose target is in another row-1 tree,
    at an allocation with no reserve pair, or at the length limit.  RANDOM_STATS keeps,
    for t = 2, 3, the median number of calls before a failed travel (with 13 pairs) and
    the number of programs whose run is the same with 13 and with 21 pairs."""
    cases = bad = 0
    typed = random_runs(True, 2, 20, 1000)
    for reason, _ in typed:
        cases += 1
        bad += reason not in ('end', 'no reserve pair')
    RANDOM_STATS['typed'] = (len(typed), sum(1 for r, _ in typed if r == 'end'),
                             max(c for _, c in typed))
    for t in (2, 3):
        runs = {n: random_runs(False, t, n, 300) for n in (12, 20)}
        for n in (12, 20):
            for reason, _ in runs[n]:
                cases += 1
                bad += reason not in ('travel fails, target in another row-1 tree',
                                      'no reserve pair', 'length limit')
        calls = sorted(c for (r, c) in runs[12] if r.startswith('travel'))
        RANDOM_STATS[t] = (len(calls), calls[0], calls[len(calls) // 2],
                           sum(1 for a, b in zip(runs[12], runs[20]) if a == b))
    return cases, bad


# ---------- section 6.11: typed programs that stop, and the levels they use ----------

# A simply typed program found among RandomProgram(seed, True, maxrank=8, budget=300)
# (seed 152) and shrunk by replacing subterms with halt while it still stops at t = 2.
FACT24_PROGRAM = ('alloc',
 'v1',
 [],
 ['v2', 'v3'],
 ('alloc',
  'v4',
  ['v2'],
  ['v5'],
  ('alloc',
   'v6',
   ['v5'],
   ['v7'],
   ('alloc',
    'v33',
    [],
    ['v34', 'v35'],
    ('alloc',
     'v37',
     [],
     ['v38', 'v39'],
     ('alloc',
      'v40',
      [],
      ['v41', 'v42'],
      ('halt', 'done'),
      ('alloc', 'v50', [], ['v51'], ('halt', 'done'), ('call', 'v38', ['v40', 'v50']))),
     ('call', 'v34', ['v37'])),
    ('call', 'v5', ['v33'])),
   ('call', 'v2', ['v6', 'v6'])),
  ('alloc',
   'v60',
   ['v4'],
   ['v61'],
   ('alloc',
    'v63',
    ['v4'],
    ['v64'],
    ('alloc',
     'v65',
     ['v64'],
     ['v66'],
     ('alloc',
      'v67',
      ['v64'],
      ['v68', 'v69'],
      ('alloc',
       'v74',
       ['v68'],
       ['v75'],
       ('alloc', 'v76', [], [], ('halt', 'token'), ('call', 'v68', ['v76', 'v76'])),
       ('alloc', 'v77', [], [], ('halt', 'token'), ('call', 'v64', ['v74', 'v77']))),
      ('alloc',
       'v78',
       ['v64', 'v67'],
       ['v79'],
       ('alloc',
        'v80',
        [],
        ['v81'],
        ('alloc',
         'v82',
         [],
         [],
         ('halt', 'token'),
         ('alloc',
          'v83',
          [],
          ['v84', 'v85'],
          ('halt', 'done'),
          ('call', 'v81', ['v82', 'v83']))),
        ('alloc',
         'v86',
         ['v64', 'v67'],
         ['v87', 'v88'],
         ('alloc',
          'v91',
          ['v67', 'v87'],
          ['v92'],
          ('call', 'v92', ['v67', 'v87']),
          ('call', 'v64', ['v91', 'v87'])),
         ('call', 'v80', ['v86']))),
       ('alloc', 'v93', [], [], ('halt', 'token'), ('call', 'v64', ['v78', 'v93'])))),
     ('call', 'v4', ['v65'])),
    ('call', 'v4', ['v63'])),
   ('call', 'v4', ['v60']))),
 ('alloc',
  'v94',
  [],
  ['v95', 'v96'],
  ('alloc', 'v97', [], [], ('halt', 'token'), ('call', 'v96', ['v97'])),
  ('alloc', 'v98', [], ['v99'], ('halt', 'done'), ('call', 'v1', ['v94', 'v98']))))

FACT24_TYPES = {'v1': ((('b',), ('b',)), (('b', 'b'),)),
 'v2': (('b',), ('b',)),
 'v3': (('b', 'b'),),
 'v33': ((((('b', 'b'), ('b',)), 'b'),), 'b'),
 'v34': (((('b', 'b'), ('b',)), 'b'),),
 'v35': 'b',
 'v37': ((('b', 'b'), ('b',)), 'b'),
 'v38': (('b', 'b'), ('b',)),
 'v39': 'b',
 'v4': ((((((('b', 'b'), ('b',)), 'b'),), 'b'),),),
 'v40': ('b', 'b'),
 'v41': 'b',
 'v42': 'b',
 'v5': (((((('b', 'b'), ('b',)), 'b'),), 'b'),),
 'v50': ('b',),
 'v51': 'b',
 'v6': ('b',),
 'v60': (((((('b', 'b'), ('b',)), 'b'),), 'b'),),
 'v61': ((((('b', 'b'), ('b',)), 'b'),), 'b'),
 'v63': (((((('b', 'b'), ('b',)), 'b'),), 'b'),),
 'v64': ((((('b', 'b'), ('b',)), 'b'),), 'b'),
 'v65': (((((('b', 'b'), ('b',)), 'b'),), 'b'),),
 'v66': ((((('b', 'b'), ('b',)), 'b'),), 'b'),
 'v67': (('b', 'b'), ('b',)),
 'v68': ('b', 'b'),
 'v69': ('b',),
 'v7': 'b',
 'v74': (((('b', 'b'), ('b',)), 'b'),),
 'v75': ((('b', 'b'), ('b',)), 'b'),
 'v76': 'b',
 'v77': 'b',
 'v78': (((('b', 'b'), ('b',)), 'b'),),
 'v79': ((('b', 'b'), ('b',)), 'b'),
 'v80': (('b', (((('b',), ((('b',),),)),), 'b')),),
 'v81': ('b', (((('b',), ((('b',),),)),), 'b')),
 'v82': 'b',
 'v83': (((('b',), ((('b',),),)),), 'b'),
 'v84': ((('b',), ((('b',),),)),),
 'v85': 'b',
 'v86': ('b', (((('b',), ((('b',),),)),), 'b')),
 'v87': 'b',
 'v88': (((('b',), ((('b',),),)),), 'b'),
 'v91': (((('b', 'b'), ('b',)), 'b'),),
 'v92': ((('b', 'b'), ('b',)), 'b'),
 'v93': 'b',
 'v94': (('b',), ('b',)),
 'v95': ('b',),
 'v96': ('b',),
 'v97': 'b',
 'v98': (('b', 'b'),),
 'v99': ('b', 'b')}


def type_check(term, env, types):
    """Simple types for terms of run() made of alloc, batch, call and halt.  A type is 'b'
    (a token) or the tuple of the argument types; `types` gives the type of every name.
    Raises AssertionError if the term is not typed."""
    op = term[0]
    if op == 'halt':
        return
    if op == 'call':
        _, f, args = term
        assert env[f] != 'b' and len(args) == len(env[f])
        assert all(env[a] == s for a, s in zip(args, env[f]))
        return
    if op == 'alloc':
        items, cont = [term[1:5]], term[5]
    else:
        assert op == 'batch'
        items, cont = term[1], term[2]
    env = dict(env)
    for x, capt, params, body in items:
        ty = types[x]
        assert all(y in env for y in capt)
        if ty == 'b':
            assert params == [] and body == ('halt', 'token')
        else:
            assert len(params) == len(ty) and all(types[q] == s for q, s in zip(params, ty))
            benv = {y: env[y] for y in capt}
            benv.update(zip(params, ty))
            type_check(body, benv, types)
        env[x] = ty
    type_check(cont, env, types)


def run_moves(prog, t, n, **kw):
    """Runs prog on prepared(t, n); returns the result ('done' or the reason of the stop)
    and the lowest row-1 level of the pivots of the row-1 up moves (None if there are
    none)."""
    M = Machine(prepared(t, n))
    try:
        res = M.run(prog, **kw)
    except Stop as ex:
        res = str(ex)
    lv = [M.level(p) for kind, p in M.moves if kind == 'row-1 up']
    return res, (min(lv) if lv else None), M


def with_tokens(prog, k):
    for i in range(k):
        prog = ('alloc', f'pad{i}', [], [], ('halt', 'token'), prog)
    return prog


def check_typed_stop():
    """Fact 24: FACT24_PROGRAM is simply typed.  From prepared(2, n) (n = 30, 40) it stops
    at a call whose target is in another row-1 tree, after a row-1 up move with pivot
    column 0.  It runs to its end from prepared(3, 30).  With k tokens made first
    (k = 1, 2, 3) it runs to its end from prepared(2, 30), and the lowest row-1 level of
    the pivots of its row-1 up moves is 2k - 1."""
    cases, bad = 1, 0
    types = dict(FACT24_TYPES, **{f'pad{i}': 'b' for i in range(3)})
    try:
        type_check(with_tokens(FACT24_PROGRAM, 3), {}, types)
    except AssertionError:
        bad += 1
    kw = dict(max_steps=4000, max_len=600000)
    for n in (30, 40):
        res, _, M = run_moves(FACT24_PROGRAM, 2, n, **kw)
        cases += 1
        bad += not (res == 'travel fails, target in another row-1 tree'
                    and ('row-1 up', 0) in M.moves)
    cases += 1
    bad += run_moves(FACT24_PROGRAM, 3, 30, **kw)[0] != 'done'
    for k in (1, 2, 3):
        res, low, _ = run_moves(with_tokens(FACT24_PROGRAM, k), 2, 30, **kw)
        cases += 1
        bad += not (res == 'done' and low == 2 * k - 1)
    return cases, bad


LEVEL_STATS = {}


def check_typed_levels():
    """Fact 25: random simply typed programs, RandomProgram(seed, True, maxrank, 300) with
    maxrank 4 and 8 (200 seeds each), run to their end from prepared(6, 30).  The levels
    they use, 6 minus the lowest row-1 level of the pivots of their row-1 up moves, are
    at most 1 for maxrank 4 and at most 2 for maxrank 8.  LEVEL_STATS keeps the counts."""
    cases = bad = 0
    for maxrank in (4, 8):
        counts = {}
        for seed in range(200):
            prog = RandomProgram(seed, True, maxrank=maxrank, budget=300).program()
            res, low, _ = run_moves(prog, 6, 30, max_steps=4000, max_len=1500000)
            used = None if low is None else 6 - low
            counts[used] = counts.get(used, 0) + 1
            cases += 1
            bad += not (res == 'done' and (used is None or used <= maxrank // 4))
        LEVEL_STATS[maxrank] = counts
    return cases, bad


def as_step(term, types):
    """The program as the body of a step s(tk, k): every value also captures k and tk, and
    every 'halt done' becomes k(tk)."""
    if term[0] == 'halt':
        return ('call', 'k', ['tk']) if term[1] == 'done' else term
    if term[0] == 'call':
        return term
    _, x, capt, params, body, cont = term
    if types[x] != 'b':
        capt, body = list(capt) + ['k', 'tk'], as_step(body, types)
    return ('alloc', x, capt, params, body, as_step(cont, types))


def induction_with_step(n, step, extra=()):
    """kappa_i(tok) = s(tok, kappa_{i+1}) for i < n, kappa_n = kfin; starts at kappa_0(tok0)."""
    nxt = lambda i: f'kap{i+1}' if i + 1 < n else 'kfin'
    items = [(f'kap{i}', ['s', nxt(i)], ['tok'], ('call', 's', ['tok', nxt(i)]))
             for i in range(n - 1, -1, -1)]
    term = ('batch', items, ('call', 'kap0', ['tok0']))
    term = ('alloc', 's', [], ['tk', 'k'], step, term)
    for a in reversed(extra):
        term = ('alloc',) + a + (term,)
    term = ('alloc', 'kfin', [], ['tok'], ('halt', 'done'), term)
    return ('alloc', 'tok0', [], [], ('halt', 'token'), term)


def nested_step(depth, m):
    """s_1(tk, k) = k(new token); s_d(tk, k) runs an induction of length m with step
    s_{d-1} that ends in k.  Returns the allocations of s_1, ..., s_{depth-1} and the body
    of s = s_depth."""
    allocs = []
    body = ('alloc', 'tok2', [], [], ('halt', 'token'), ('call', 'k', ['tok2']))
    for d in range(2, depth + 1):
        allocs.append((f's{d-1}', [f's{d-2}'] if d > 2 else [], ['tk', 'k'], body))
        nxt = lambda i: f'q{d}_{i+1}' if i + 1 < m else 'k'
        items = [(f'q{d}_{i}', [f's{d-1}', nxt(i)], ['tok'], ('call', f's{d-1}', ['tok', nxt(i)]))
                 for i in range(m - 1, -1, -1)]
        body = ('batch', items, ('call', f'q{d}_0', ['tk']))
    return allocs, body


def nested_induction(n, depth, m=3):
    allocs, body = nested_step(depth, m)
    prog = induction_with_step(n, body, allocs)
    # s captures s_{depth-1}
    if depth > 1:
        prog = _capture(prog, 's', f's{depth-1}')
    return prog


def _capture(term, name, y):
    if term[0] == 'alloc':
        _, x, capt, params, body, cont = term
        if x == name:
            capt = list(capt) + [y]
        return ('alloc', x, capt, params, body, _capture(cont, name, y))
    return term


def twice_induction(n):
    """kappa_i(g) = T(g, kappa_{i+1}) for i < n, kappa_n(g) = g(x, cfin); starts at
    kappa_0(h), with T(g, c) = c(g o g)."""
    nxt = lambda i: f'kap{i+1}' if i + 1 < n else 'kfin'
    items = [(f'kap{i}', ['T', nxt(i)], ['g'], ('call', 'T', ['g', nxt(i)]))
             for i in range(n - 1, -1, -1)]
    term = ('batch', items, ('call', 'kap0', ['h']))
    term = ('alloc', 'kfin', ['x', 'cfin'], ['g'], ('call', 'g', ['x', 'cfin']), term)
    return with_prelude(('alloc',) + TWICE + (term,))


def accumulation_types():
    G = ('b', ('b',))
    ty = {'tok0': 'b', 'tok': 'b', 'tok2': 'b', 'tk': 'b', 'k': ('b',), 'kfin': ('b',),
          's': G, 's1': G, 's2': G, 's3': G}
    ty.update({f'kap{i}': ('b',) for i in range(8)})
    ty.update({f'q{d}_{i}': ('b',) for d in range(2, 5) for i in range(8)})
    ty.update(FACT24_TYPES)
    tw = {'h': G, 'y': 'b', 'x': 'b', 'cfin': ('b',), 'r': 'b', 'T': (G, (G,)), 'g': G,
          'c': (G,), 'gg': G, 'kk': ('b',), 'kfin': (G,), 'k': ('b',)}
    tw.update({f'kap{i}': (G,) for i in range(8)})
    return ty, tw


def check_no_accumulation():
    """Fact 26: the lowest row-1 level of the pivots of the row-1 up moves does not depend
    on n in three typed families, which all run to their end at t = 2: FACT24_PROGRAM as
    the step of an induction of length n (n = 1, 2, 3; prepared(2, 40)); induction values
    nested to depth d (d = 1, 2, 3) with outer length n = 3, 6 (prepared(2, 12)); and the
    induction g -> g o g of length n (n = 1, ..., 4; prepared(2, 12))."""
    cases = bad = 0
    ty, tw = accumulation_types()
    families = [
        ([induction_with_step(n, as_step(FACT24_PROGRAM, FACT24_TYPES)) for n in (1, 2, 3)], 40, ty),
        ([nested_induction(n, d) for d in (1, 2, 3) for n in (3, 6)], 12, ty),
        ([twice_induction(n) for n in (1, 2, 3, 4)], 12, tw),
    ]
    for progs, pairs, types in families:
        lows = set()
        for prog in progs:
            cases += 1
            try:
                type_check(prog, {}, types)
            except AssertionError:
                bad += 1
                continue
            res, low, _ = run_moves(prog, 2, pairs, max_steps=100000, max_len=2000000)
            bad += res != 'done'
            lows.add(low)
        bad += len(lows) != 1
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
        ('fact 14 (expansion creates no depth)', check_local_depth()),
        ('fact 15 (copies keep depth)', check_copy_depth()),
        ('fact 16 (the up move restores the region)', check_up_restores()),
        ('fact 17 (copies keep the capacity of a record)', check_capacity()),
        ('fact 18 (slack at the start)', check_initial_slack()),
        ('fact 19 (a prepared region)', check_prepared()),
        ('fact 20 (allocations and a call with the prepared region)', check_reserve_example()),
        ('fact 21 (repeated calls of one value)', check_repeated_calls()),
        ('fact 22 (programs written by hand)', check_hand_programs()),
        ('fact 23 (random programs)', check_random_programs()),
        ('fact 24 (a typed program that stops at t = 2)', check_typed_stop()),
        ('fact 25 (levels used by random typed programs)', check_typed_levels()),
        ('fact 26 (no accumulation over an induction)', check_no_accumulation()),
    ]:
        print(f'{name}: {cases} cases, {bad} failures')
    n, ends, most = RANDOM_STATS['typed']
    print(f'  fact 23, typed: {ends} of {n} programs end; at most {most} calls')
    for t in (2, 3):
        fails, least, median, same = RANDOM_STATS[t]
        print(f'  fact 23, untyped, t={t}: {fails} of 300 stop at a failed travel; calls before'
              f' it: least {least}, median {median}; {same} of 300 runs are the same with 13'
              f' and 21 pairs')
    for maxrank in (4, 8):
        counts = LEVEL_STATS[maxrank]
        low = sum(c for u, c in counts.items() if u is None or u <= 0)
        print(f'  fact 25, maxrank {maxrank}: programs using at most 0 levels {low}, '
              f'1 level {counts.get(1, 0)}, 2 levels {counts.get(2, 0)}')
