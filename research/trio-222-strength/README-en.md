[← Back](../../README.md) | [Chinese](README.md) | [English](README-en.md) | [Japanese](README-ja.md)

# The strength of (0,0,0)(1,1,1)(2,2,2)

This document studies the theory $`T`$ whose proof-theoretic ordinal is the order type of the initial segment $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$ of BMS (the arrays of the trio sequence that start with $`(0,0,0)(1,1,1)(2,2,\{1,0\})\cdots`$).

- **Existing results**: hzyhhzy has shown $`|\Pi^1_2\text{-}\mathsf{CA}_0| \le \text{trio sequence} \le |\Pi^1_4\text{-}\mathsf{CA}_0|`$ (the left inequality in Lean, the right one on paper). The equality $`|\Pi^1_2\text{-}\mathsf{CA}_0| = \text{trio sequence}`$ is stated to be open (§1)
- **Formalized result**: This segment equals the set of "generated arrays with at most 3 rows whose bottom-row values are only $`0, 1`$" (Lean, §2)
- **Conjecture**: $`T = \Pi^1_2\text{-}\mathsf{CA}_0`$. That is, $`\mathrm{ot}(\downarrow(0,0,0)(1,1,1)(2,2,2)) = |\Pi^1_2\text{-}\mathsf{CA}_0|`$. If this is true, $`|\Pi^1_2\text{-}\mathsf{CA}_0|`$ is strictly smaller than the whole trio sequence (§3)
- **Rejected candidate**: Arai's $`\Sigma^{1-}_2\text{-}\mathsf{CA} + \Pi^1_1\text{-}\mathsf{CA}_0`$ is considered too small (§4)
- **Relation to proof methods**: Why Hunter-style labelling and hzyhhzy's ranking, as they are, do not reach $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$ (§1, §5)
- **Can Goucher's method decide it**: There is exactly one array $`X`$ with $`\rho(X) = \lvert \Pi^1_2\text{-}\mathsf{CA}_0 \rvert`$, and $`(0,0,0)(1,1,1) \prec X \preceq (0,0,0,0)(1,1,1,1)`$. Goucher's method alone cannot determine $`X`$. We state the two claims that are needed and the obstacle to them (in $`\downarrow(2,2,2)`$, every column has at most one ancestor in row 2) (§6.3). We state a proposal to move hzyhhzy's machine into $`\downarrow(2,2,2)`$, and the restriction that remains in this proposal (the only rank-3 value that can receive a new argument is the most recent one) (§6.4). The same restriction gives a contradiction one level lower (arrays with 2 rows and $`\Pi^1_1\text{-}\mathsf{CA}_0`$). The difference between the two levels is this. Among the values made under a new record, the ones that reach a call of an old record are only rank 0 at the lower level, and up to the arithmetic level (rank 1) at the $`\Pi^1_2`$ level (§6.5). There are two moves between the region of an old record and the new context (the down move carries values up to rank 1, and the up move carries values up to rank 2), and continuations do not need to be passed. The remaining restriction is that, in the region of an old record, the receipts of $`\Pi^1_1`$ and $`\Pi^1_2`$ sets of the new context cannot be opened (§6.6). In hzyhhzy's program, the situations that meet this restriction do not occur, so no reordering is needed. However, §6.6 and this conclusion rely only on the fact that the needed moves are possible now. This kind of argument works regardless of rank, and when applied to $`\Pi^1_4\text{-}\mathsf{CA}_0`$ it gives a wrong conclusion, so it does not decide the question. What decides it is that the needed moves remain possible afterwards (the room left in the array) (§6.7). We compare the forms of room. In $`\downarrow S(H,1)`$, any number of records can be stacked. What is restricted is the depth of the chain in the row one below, inside the region of a record (at most $`t+1`$, and it does not increase under expansion). This is the opposite form to hzyhhzy's machine. With 2 rows, the restriction on the top row corresponds to removing set parameters from the top-level comprehension ($`\Pi^1_1\text{-}\mathsf{CA}_0^-`$, the Bachmann–Howard ordinal). Taking the same form with 3 rows gives Arai's theory, which does not agree with the conjecture. The remaining question is whether the nesting depth of rank-2 values between records can be bounded by the derivation alone (§6.8). This depth is not an obstacle. If pairs of columns of depths 1 and 2 are laid out in advance in the region of a record, the pairs play the role of hzyhhzy's reserve chain, and the instructions that make and call values can be carried out with $`t = 2`$ (checked on an example). This construction does not use ranks, so by the argument of §6.7 it must fail at some other instruction. Finding that instruction is the remaining question (§6.9). When programs are run on this construction, every instruction becomes one of 3 operations: making one value, making several values at once (an up move with index $`n`$), and calling a value. None of the typed programs we tried stopped. Untyped programs stop at a call once the value is in another row-1 tree. The argument of §6.7 requires stopping only for programs made from derivations about presentations of order type at least $`\rho(S(2,1)[2])`$, so experiments do not find where the construction stops. No construction that fixes the depth $`t`$ of the initial array reaches $`\rho(S(2,1))`$, so the question becomes which part of a typed program needs depth 3 or more (§6.10). Typed programs, too, can stop at $`t = 2`$. But they do not stop once one value is made beforehand, and in the range we tried the height used by one run is at most 2 and does not accumulate over an induction. The stop that the argument of §6.7 requires should come from a form such as one in which the height used grows with the answers of the oracle, but no such form has been found yet (§6.11)

## 0. Notation

| Symbol | Meaning |
|---|---|
| $`A[n]`$ | The expansion of BM4 |
| $`A \prec B`$ | $`A`$ is reached from $`B`$ by one or more expansions (the order of BMS) |
| $`\downarrow B`$ | $`\{A \mid A \prec B\}`$ |
| $`\rho(B)`$ | The order type of $`\downarrow B`$ |
| $`S(H, k)`$ | The diagonal array $`(0,\dots,0)(1,\dots,1)\cdots(k+1,\dots,k+1)`$ with $`H+1`$ rows |
| $`\alpha <_1 \beta`$ | $`L_\alpha \prec_{\Sigma_1} L_\beta`$ ($`\alpha`$ is $`\beta`$-stable). Hunter's paper writes this as $`<_0`$ |
| $`\lvert T \rvert`$ | The proof-theoretic ordinal of the theory $`T`$ |

$`S(2,1) = (0,0,0)(1,1,1)(2,2,2)`$ and $`S(1,1) = (0,0)(1,1)(2,2)`$.

## 1. Existing results: upper and lower bounds by the number of rows

hzyhhzy's [proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) (published 2026-12-05) gives bounds from both sides, with the following notation.

| Symbol | Meaning |
|---|---|
| $`p_n`$ | $`\lvert \Pi^1_n\text{-}\mathsf{CA}_0 \rvert_{\mathrm{WO}}`$. The supremum of the order types of the recursive linear orders whose well-foundedness $`\Pi^1_n\text{-}\mathsf{CA}_0`$ proves |
| $`\beta_H`$ | The order type of the set of all generated arrays with at most $`H`$ rows. $`\beta_1 = \varepsilon_0`$, $`\beta_2 = \psi_0(\Omega_\omega)`$, and $`\beta_3`$ is the ordinal position of the limit $`(0,0,0,0)(1,1,1,1)`$ of the trio sequence |
| $`D_H(t)`$ | $`(0^H)(1^H)\cdots(t^H)`$. $`\beta_H = \sup_t \rho(D_H(t))`$ |

```math
\beta_{n-1} \le p_n \le \beta_{n+1} \qquad (n \ge 2)
```

| Inequality | Status | Method |
|---|---|---|
| $`p_n \le \beta_{n+1}`$ ($`n \ge 1`$) | Lean (`pto_le_next_row`). $`p_2 \le \beta_3`$ has no assumptions (`pi12_le_three_rows`) | Goucher's "proof → program" translation, with the width bounded by $`n+1`$ through the number of set-quantifier blocks of $`\Pi^1_n`$ comprehension. The execution states are ranked by arrays of height $`n+1`$ |
| $`\beta_{n-1} \le p_n`$ | Paper proof. Lean covers only $`n = 2`$. For $`n \ge 3`$, it assumes the derivation of the chart statements | Hunter's labels (row $`r`$ ↦ $`\Sigma_{r+1}`$-elementarity). The $`\Sigma_h`$ chains are built by strong dependent choice (which is $`\Pi^1_4`$-conservative over $`\Pi^1_{h+1}\text{-}\mathsf{CA}_0`$) |

For the trio sequence, the following holds (the right inequality is a paper proof).

```math
\lvert \Pi^1_2\text{-}\mathsf{CA}_0 \rvert = p_2 \ \le\ \beta_3 \ \le\ p_4 = \lvert \Pi^1_4\text{-}\mathsf{CA}_0 \rvert
```

In particular, the termination of the trio sequence can be proved in $`\Pi^1_4\text{-}\mathsf{CA}_0`$ (paper proof).

The same repository states $`p_2 = \beta_3`$ as open (the question of MathOverflow question [518288](https://mathoverflow.net/q/518288)). Since $`p_0 = \beta_1`$ and $`p_1 = \beta_2`$, $`p_n = \beta_{n+1}`$ is the natural extrapolation.

**Relation to this document.**

- The conjecture of this document, $`p_2 = \rho(S(2,1))`$, does not contradict $`p_2 \le \beta_3`$. If the conjecture is true, then $`p_2 < \beta_3`$, and the extrapolation $`p_n = \beta_{n+1}`$ fails at $`n = 2`$
- An argument in that direction: since $`\Pi^1_2\text{-}\mathsf{CA}_0 \subseteq \Pi^1_2\text{-}\mathsf{CA}+\mathsf{BI}`$, we have $`p_2 \le \lvert \Pi^1_2\text{-}\mathsf{CA}+\mathsf{BI} \rvert`$. By the googology landmarks (§3.1 (d)), the right-hand side is about $`\rho((0,0,0)(1,1,1)(2,2,2)(1,1,1))`$, which is smaller than $`\beta_3`$. Since the landmarks are not proved, this argument is also conditional
- The ranking for the upper bound $`p_2 \le \beta_3`$ uses, for references of the top rank, an ancestor chain in row 2 of length $`F(d)`$ (reserve, $`F(1) = 4`$). An ancestor in row 2 has a strictly smaller bottom-row value, so the length of an ancestor chain in row 2 does not exceed the number of distinct bottom-row values. Therefore, by the characterization in §2, this ranking goes outside $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$. To show $`p_2 \le \rho(S(2,1))`$, a ranking that does not use long chains in row 2 is needed

## 2. Characterization of the segment (proved in Lean)

### 2.1 The bottom row does not increase under expansion

In the expansion $`A[n]`$, values increase only in the rows $`k < m_0`$, which are above the maximal parent row $`m_0`$. Since $`m_0`$ is less than the number of rows, the bottom row does not increase. Moreover, the expansion does not copy the last column itself (neither the good part nor the bad part contains the last column). Therefore

```math
\text{bottom-row values of } A[n] \subseteq \{\, \text{bottom-row values of } A \text{ outside its last column} \,\}
```

### 2.2 Theorem

**Theorem.** For a generated array $`A`$,

```math
A \prec S(H, k) \iff (\text{number of rows of } A) \le H + 1 \ \text{and}\ (\text{every entry of row } H \text{ of } A) \le k
```

**Proof.**
- ($`\Rightarrow`$) In row $`H`$ of $`S(H,k)[n]`$, only the values $`0, \dots, k`$ appear. These are the values of $`S(H,k)`$ outside its last column (§2.1). The number of rows does not increase under expansion, and by §2.1 the upper bound on row $`H`$ is also preserved under expansion
- ($`\Leftarrow`$) By the trichotomy of generated arrays (upstream's `bm4_strictWellOrder_l`), one of $`A = S(H,k)`$, $`A \prec S(H,k)`$, $`S(H,k) \prec A`$ holds. Row $`H`$ of the last column of $`S(H,k)`$ is $`k+1`$, so the first case does not occur. In the third case, the property of $`A`$ is preserved under expansion, so $`S(H,k)`$ would also satisfy the property, which is a contradiction for the same reason. $`\square`$

**Corollary (trio).** $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$ = the set of all generated arrays with at most 3 rows whose row-2 values lie in $`\{0,1\}`$.

**Corollary (pair).** $`\downarrow(0,0)(1,1)(2,2)`$ = the set of all generated arrays with at most 2 rows whose row-1 values lie in $`\{0,1\}`$. The order type of this segment is the Bachmann–Howard ordinal $`\psi(\varepsilon_{\Omega+1}) = \lvert \mathsf{KP} \rvert = \lvert \mathsf{ID}_1 \rvert`$.

The user's phrase "the strength of $`(0,0,0)(1,1,1)(2,2,\{1,0\})`$" can be restated precisely as "the strength of the trio sequence whose bottom row is in $`\{0,1\}`$".

### 2.3 Correspondence with Lean

File: [`YesMetaZFC/BMS/BottomRowSegment.lean`](../../YesMetaZFC/BMS/BottomRowSegment.lean) (the axioms used are only `propext`, `Classical.choice`, `Quot.sound`)

| Mathematics | Lean |
|---|---|
| The bottom row does not increase (untrimmed expansion) | `raw_row_l` |
| The same (`ValidArray.expand`) | `expand_row_l` |
| "Number of rows $`\le H+1`$, row $`H`$ $`\le k`$" | `bottom_l H k` |
| Preserved by expansion, paths and descent | `expand_l`, `path_l`, `descent_l` |
| $`S(H,k)`$ | `target_l H k` |
| $`S(2,1) = (0,0,0)(1,1,1)(2,2,2)`$ | `trio_target_l` |
| ($`\Rightarrow`$) | `below_l` |
| Neither above nor equal to $`S(H,k)`$ (no trichotomy needed) | `not_above_l` |
| Theorem | `below_iff_l` |
| Corollaries (trio / pair) | `trio_l`, `pair_l` |

`below_iff_l` takes the trichotomy as the hypothesis `StrictWellOrder GeneratedArray GeneratedStrictDescent`. The bridge stage's `bm4_strictWellOrder_l` gives this hypothesis unconditionally.

## 3. Conjecture: $`\Pi^1_2\text{-}\mathsf{CA}_0`$

```math
\mathrm{ot}\bigl(\downarrow(0,0,0)(1,1,1)(2,2,2)\bigr) \overset{?}{=} \lvert \Pi^1_2\text{-}\mathsf{CA}_0 \rvert
```

By Simpson's conservativity result ($`\Sigma^1_3\text{-}\mathsf{AC}_0`$ is $`\Pi^1_4`$-conservative over $`\Pi^1_2\text{-}\mathsf{CA}_0`$), $`\Delta^1_3\text{-}\mathsf{CA}_0`$ and $`\Sigma^1_3\text{-}\mathsf{AC}_0`$ also have the same ordinal.

### 3.1 Evidence

**(a) Theorem 5.5 of Rathjen 1995.** For the notation system $`T(\theta)`$ built from a chain $`(E_\alpha)_{\alpha<\theta}`$ of Σ₁-elementary ordinals ($`L_{E_\alpha} \prec_{\Sigma_1} L_{E_\beta}`$), the following is claimed.

| Theory | $`\theta`$ |
|---|---|
| $`\Pi^1_2\text{-}\mathsf{CA}_0`$ | $`\omega`$ |
| $`\Pi^1_2\text{-}\mathsf{CA} + \mathsf{BI}`$ ($`\equiv \mathsf{KP} + \Sigma_1\text{-Sep}`$) | $`\omega + 1`$ |
| $`\Delta^1_3\text{-}\mathsf{CA}`$ | $`\varepsilon_0`$ |

That is, $`\lvert \Pi^1_2\text{-}\mathsf{CA}_0 \rvert`$ is "the supremum of the values obtained by collapsing finite Σ₁ chains $`E_0 <_1 \cdots <_1 E_{n-1}`$ of length $`n`$". The top element $`E_\omega`$ for $`\theta = \omega + 1`$ corresponds to the first nonprojectible ordinal.

Note: this paper is an announcement of results. The definition of $`T(\theta)`$ is only partly given, and there are no proofs. The paper announced as the full analysis has not been published. What has been published goes only up to the parameter-free version (Rathjen 2005, $`\mathsf{KPi} + \exists\,\text{stable}`$). We searched again on 2026-12-07 and found no published ordinal analysis of $`\Pi^1_2\text{-}\mathsf{CA}_0`$. The closest publication is Arai's analysis of a single stable ordinal (arXiv:2208.12944, §4), which treats a theory weaker than $`\Pi^1_2\text{-}\mathsf{CA}_0`$.

**(b) Hunter's estimate.** The introduction of Hunter (arXiv:2307.04606) states the following as an informal estimate.

```math
\mathrm{ot}\bigl(\downarrow(0,0,0)(1,1,1)(2,2,2)\bigr) \approx \sup_n \psi\bigl(\min\{\alpha_0 \mid \exists \alpha_1,\dots,\alpha_n\ \ \alpha_0 <_1 \alpha_1 <_1 \cdots <_1 \alpha_n\}\bigr)
```

This has the same form as $`\theta = \omega`$ in (a): "the supremum of the collapses of finite-length Σ₁ chains".

**(c) The Π¹₂ ordinal (a different quantity).** Theorem 4.20 of Jeon (arXiv:2406.03801) lists the following for the Σ¹₂-soundness ordinal, as a result of Aguilera–Pakhomov (arXiv:2109.11652, Theorem 36). Footnote 8 of the same paper says that the value for $`\Pi^1_2\text{-}\mathsf{CA}_0`$ was corrected by a private communication from Aguilera, because the value in the original paper was wrong.

```math
s^1_2(\Pi^1_2\text{-}\mathsf{CA}_0) = \sup_n \sigma_n, \qquad \sigma_n = \min\{\alpha \mid \exists\, \alpha_0 < \cdots < \alpha_{n-1} = \alpha\ \ L_{\alpha_0} \prec_{\Sigma_1} \cdots \prec_{\Sigma_1} L_{\alpha_{n-1}}\}
```

In the same table, $`s^1_2(\mathsf{ACA}_0) = \omega_1^{\mathrm{CK}}`$ and $`s^1_2(\Pi^1_1\text{-}\mathsf{CA}_0) = \omega_\omega^{\mathrm{CK}}`$. $`s^1_2`$ is a different quantity from the proof-theoretic ordinal (the Π¹₁ ordinal). But by the same correspondence as "$`|\mathsf{ACA}_0| = \psi(\Omega)`$ and $`\omega_1^{\mathrm{CK}}`$" and "$`|\Pi^1_1\text{-}\mathsf{CA}_0| = \psi(\Omega_\omega)`$ and $`\omega_\omega^{\mathrm{CK}}`$", the Π¹₁ ordinal of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ is expected to be the collapse of finite Σ₁ chains. This agrees with (a) and (b).

**(d) Googology landmarks.** The googology wiki (the BMS page of the Miraheze version) lists the following correspondence as an "unproven guess".

| Array | Ordinal that is collapsed |
|---|---|
| $`(0,0,0)(1,1,1)(2,2,0)(3,1,0)(2,0,0)`$ | $`(+1)`$-stable |
| $`(0,0,0)(1,1,1)(2,2,2)(1,1,1)`$ | nonprojectible |

The collapse of the nonprojectible corresponds to $`\lvert \mathsf{KP} + \Sigma_1\text{-Sep} \rvert = \lvert \Pi^1_2\text{-}\mathsf{CA} + \mathsf{BI} \rvert`$ ($`\theta = \omega + 1`$ in (a)). This is consistent with the conjecture that $`(2,2,2)`$ corresponds to $`\theta = \omega`$, just below it.

**(e) Structural analogy.** When the trio sequence is placed next to the pair sequence, the roles of the rows are shifted by one level.

| | Upper bound of the sequence | Form of the fundamental sequence $`[n]`$ | Theory |
|---|---|---|---|
| Pair | $`(0,0,0)(1,1,1)`$ | $`(0,0)(1,1)\cdots(n,n)`$: a chain in row 1 | $`\Pi^1_1\text{-}\mathsf{CA}_0 = \bigcup_n \mathsf{ID}_n`$ ($`n`$ admissible ordinals) |
| Trio | $`(0,0,0)(1,1,1)(2,2,2)`$ | $`(0,0,0)(1,1,1)(2,2,1)\cdots(n{+}1,n{+}1,1)`$: a chain in row 1 under a root in row 2 | $`\Pi^1_2\text{-}\mathsf{CA}_0`$ (a Σ₁ chain of $`n`$ elements) |

The difference between $`\Pi^1_1\text{-}\mathsf{CA}_0`$ and $`\Pi^1_1\text{-}\mathsf{CA}`$ (with induction) is the difference between $`\Omega_\omega`$ and $`\Omega_{\varepsilon_0}`$. This has the same form as the difference between $`\theta = \omega`$ and $`\theta = \varepsilon_0`$ in (a).

### 3.2 Consequence

If the conjecture is true, the whole trio sequence $`(0,0,0,0)(1,1,1,1)`$ is strictly stronger than $`\Pi^1_2\text{-}\mathsf{CA}_0`$. This is because the arrays that use $`2`$ or more in the bottom row lie outside $`\Pi^1_2\text{-}\mathsf{CA}_0`$. We consider that the view "the whole trio sequence $`= \Pi^1_2\text{-}\mathsf{CA}_0`$" does not hold.

## 4. Rejected candidate: $`\Sigma^{1-}_2\text{-}\mathsf{CA} + \Pi^1_1\text{-}\mathsf{CA}_0`$

Arai (arXiv:2208.12944) analyzed $`\mathsf{KP}\ell^r + (M \prec_{\Sigma_1} V)`$. Its ordinal is $`\psi_\Omega(\Omega_{\mathbb{S}+\omega})`$, and it contains $`\Sigma^{1-}_2\text{-}\mathsf{CA} + \Pi^1_1\text{-}\mathsf{CA}_0`$. One could consider assigning this to $`(2,2,2)`$, but we consider it too small for the following reasons.

1. This theory uses only the stable ordinal $`\mathbb{S}`$ and the admissible ordinals $`\Omega_{\mathbb{S}+n}`$ above it. That is, it uses only the Σ₁ relation of one pair, $`\mathbb{S} <_1 \mathbb{S}^{+\omega}`$
2. If there is a chain $`\alpha_0 <_1 \alpha_1 <_1 \alpha_2`$ of length 3, then $`\alpha_1`$ is $`(+1)`$-stable, so it is a limit of admissible ordinals. Hence $`\alpha_0 <_1 \alpha_0^{+n}`$ holds for all $`n`$. Therefore the level of this theory is below the stage $`n = 2`$ in Hunter's estimate
3. There is an analogy that suggests "this theory corresponds to $`(2,2,2)`$". The map $`(a,b) \mapsto (a,a,b)`$ sends $`(0,0)(1,1)(2,2)`$ of the pair sequence ($`\mathsf{KP}`$: one admissible ordinal and the ordinary ordinals above it) to $`(0,0,0)(1,1,1)(2,2,2)`$. But the image of this map consists only of arrays whose row 0 and row 1 are equal. Between the images lie arrays that represent the hierarchy of reflection, such as $`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0) \approx \psi_\Omega(\psi_I(0))`$ and $`(0,0,0)(1,1,1)(2,1,1)(3,1,1)(3,1,0)(4,2,0) \approx \psi_\Omega(\Omega_{M+1})`$ (the Miraheze table). Therefore the size cannot be read off from this map

For the same reason, we consider that the parameter-free version $`\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI} + (\Pi^1_2\text{-}\mathsf{CA})^-`$ (Rathjen 2005, $`\mathsf{KPi} + \exists\,\text{stable}`$) is also below $`(2,2,2)`$.

## 5. Relation to the upstream proof method

Upstream (a formalization of Hunter's proof) uses `stableLt m` for the label relation of row $`m`$. This is $`\Sigma_{c(m)}`$-elementarity in the constructible hierarchy, where $`c`$ is a strictly increasing numbering (in Hunter's original paper, $`c(m) = m+1`$).

- For arrays with 3 rows, row 2 uses $`\Sigma_{c(2)}`$-elementary pairs. To satisfy condition (d) of finite reflection (Lemma 2.6), "move the row-$`m`$ relation to the upper end $`\beta`$ to a relation to the upper end $`\alpha`$", elementarity one level higher is needed
- Even if we restrict to $`\downarrow(2,2,2)`$, the labels of the seeds $`S(2,n)`$ need chains that are related at every layer, so the relation of row 2 cannot be dropped
- Therefore a theory that shows well-foundedness by this method needs enough strength to handle $`\Sigma_3`$ chains. hzyhhzy's paper proof shows $`\beta_3 \le p_4`$ ($`\Pi^1_4\text{-}\mathsf{CA}_0`$) by exactly this method (§1). It does not reach $`\Pi^1_2\text{-}\mathsf{CA}_0`$
- The Z₂ derivation in Lean takes the form of a semantic proof in all models of Z₂, which is turned back into a derivation by the completeness theorem. Therefore an upper bound on the complexity of the comprehension axioms used has not been formally extracted

To show the well-foundedness of $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$ in $`\Pi^1_2\text{-}\mathsf{CA}_0`$, we think that a label system like the following is needed for the arrays whose bottom row is in $`\{0,1\}`$ (§2 showed that the segment equals the set of these arrays).

| Row | Candidate relation |
|---|---|
| Row 2 | $`<_1`$ (Σ₁-elementarity) |
| Rows 0, 1 | Reflection relations weaker than $`<_1`$ (the family of admissibility and $`\Pi_n`$-reflection) |

The obstacle is condition (d). From $`\alpha <_1 \beta`$ alone, a relation of the form "$`y \mathrel{\lhd_1} \beta`$" cannot be pulled down to "$`y' \mathrel{\lhd_1} \alpha`$". Hunter handles this by raising elementarity by one level, and the strength increases by that amount.

## 6. Remaining problems

### 6.1 The required array is unique

The set of all generated arrays is well-ordered by the order of BMS. So $`\rho`$ is a bijection from the set of all generated arrays to the set of all ordinals less than $`\lvert \mathrm{BM4} \rvert`$. Since $`p_2 < \lvert \mathrm{Z}_2 \rvert = \lvert \mathrm{BM4} \rvert`$, there is exactly one generated array $`X`$ that satisfies the following.

```math
\rho(X) = p_2 = \lvert \Pi^1_2\text{-}\mathsf{CA}_0 \rvert
```

$`\Pi^1_2\text{-}\mathsf{CA}_0`$ is strictly stronger than $`\Pi^1_1\text{-}\mathsf{CA}_0`$, so $`\beta_2 = p_1 < p_2`$. Together with $`p_2 \le \beta_3`$ from §1, the following holds. $`\preceq`$ means "equal or $`\prec`$".

```math
(0,0,0)(1,1,1) \prec X \preceq (0,0,0,0)(1,1,1,1)
```

All arrays with at most 2 rows are below $`(0,0,0)(1,1,1)`$. Therefore $`X`$ is either an array with 3 rows or the limit $`(0,0,0,0)(1,1,1,1)`$ of the trio sequence itself. The conjecture of §3 is $`X = S(2,1)`$.

### 6.2 Two inequalities

The conjecture $`p_2 = \rho(S(2,1))`$ splits into two inequalities.

| Inequality | Meaning | Status |
|---|---|---|
| $`\rho(S(2,1)) \le p_2`$ | $`\Pi^1_2\text{-}\mathsf{CA}_0 \vdash \mathrm{WF}(\downarrow S(2,1)[n])`$ holds for all $`n`$ | Hunter-style labels need $`\Pi^1_4`$. A label system with Σ₁ for row 2 is needed (§5, (B) of §6.3). By §2, the targets are limited to arrays whose bottom row is in $`\{0,1\}`$. The existence of finite-length Σ₁ chains is expected to be obtained in $`\Pi^1_2\text{-}\mathsf{CA}_0`$ by carrying out hzyhhzy's chain construction (written for $`h \ge 3`$ in the paper proof) with $`h = 1`$ (consistent with §3.1 (c)) |
| $`p_2 \le \rho(S(2,1))`$ | Embed the proofs of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ into $`\downarrow S(2,1)`$ | hzyhhzy's ranking for $`p_2 \le \beta_3`$ needs to be improved to a form that does not use long ancestor chains in row 2 (§1, (A) of §6.3) |

### 6.3 Can Goucher's method determine the array

The mathematics of Goucher's proof ([apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)) is explained in [guide-of-z2-eq-bm4](https://github.com/koteitan/guide-of-z2-eq-bm4). This section examines whether that method can determine $`X`$.

**Conclusion.** This method alone cannot determine it. What this method gives is only the number of rows of the array. Even with the improvement of §1 that fixes the number of rows, it narrows down only to $`\beta_2 < p_2 \le \beta_3`$. To determine $`X`$, new parts are needed in both directions.

**What the method gives.**

| Direction | Method | Result obtained |
|---|---|---|
| $`\lvert \mathrm{Z}_2 \rvert \le \lvert \mathrm{BM4} \rvert`$ ([chapter 5 of the guide](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/en/05-bm4-lower-calculus.md), [chapter 6](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/en/06-bm4-lower-machine.md)) | Turn a derivation into a program, and rank the states of the execution by arrays. One row is used for each type rank $`0, \dots, V`$, and row $`V+1`$ is used for fuel. The seed is $`(0^{V+3})(1^{V+3})`$ | The rank increases with universal quantification and implication, so $`V`$ becomes larger depending on the derivation. Even derivations of PA need $`V+2`$ rows |
| $`\lvert \mathrm{BM4} \rvert \le \lvert \mathrm{Z}_2 \rvert`$ (chapters 7 to 11 of the guide) | For each height $`h`$, build the frame of labels and the representation of the seed inside each model of Z₂, and turn this back into a derivation by the completeness theorem | The formulas used become more complex as $`h`$ grows. It uses all of Z₂ |

In both directions, the result takes the form "below the seed of height $`h`$" (Lemma 1 of [chapter 4 of the guide](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/en/04-main.md)). What follows is only $`\lvert \mathrm{Z}_2 \rvert = \lvert \mathrm{BM4} \rvert`$, obtained by taking the supremum over $`h`$. hzyhhzy's improvement in §1 separated both directions by the number of rows. For $`n = 2`$, it gives $`\beta_1 \le p_2 \le \beta_3`$. This lower bound is weaker than the known $`p_1 = \beta_2 \le p_2`$.

**Two claims needed to show $`X = S(2,1)`$.** The fundamental sequence of $`S(2,1)`$ is as follows.

```math
S(2,1)[n] = (0,0,0)(1,1,1)(2,2,1)(3,3,1)\cdots(n+1,n+1,1)
```

This was computed by hand from the definition of expansion. It was also checked for $`n \le 3`$ by a program that runs the definition directly. The bad root is column 1, and $`m_0 = 2`$. Only row 0 and row 1 increase. In this array, column 0 is the only root in row 2. Each of the columns $`1, \dots, n+1`$ is a child of column 0 in row 2. These columns form one ancestor chain in row 1. That is, if $`1 \le i < j \le n+1`$, then column $`i`$ is an ancestor of column $`j`$ in row 1.

(A) For $`p_2 \le \rho(S(2,1))`$, the following machine is needed: for each derivation, there is some $`n`$ such that the initial array is below $`S(2,1)[n]`$ and the array decreases at each step.

- Stages 1, 2 and 4 of the guide's method (compilation, the challenger, and embedding by the least reachable array) can be used as they are, for any target array. What remains is stage 3 (descent at each step).
- Stage 3 is equivalent to "the height of the execution tree is less than $`\rho(S(2,1)[n])`$". The same argument for the case of 1 row is Property 1 in [chapter 5 of the misc part of the guide](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/misc/pa-leq-prss/en/05-machine.md). That is, stage 3 is the ordinal analysis of the compiled program itself. The method does not give this.
- There is a concrete obstacle. By the corollary of §2, the bottom row of an array below $`S(2,1)`$ lies in $`\{0,1\}`$. The row-2 parent of a column whose bottom row is 1 is a column whose bottom row is 0. That column has no row-2 parent. Hence **every column has at most one ancestor in row 2**. The following follows from this.
  - The fuel chain of the guide's machine is placed in row $`V+1`$ ($`V+1 \ge 3`$). It cannot be placed in an array with 3 rows.
  - hzyhhzy's reserve needs $`F(d)`$ ancestors in row 2 ($`F(1) = 4`$).
  - In both machines, to call a value, the record of that value must be the parent (axis) of the live column in the row allocated to the rank of the value (Definitions 4 and 5 of chapter 6 of the guide). In hzyhhzy's arrangement, values of rank 3 are placed in row 2. Hence only one value of rank 3 can be called from the live column. We think that this is not enough for derivations that use sets defined by $`\Pi^1_2`$ comprehension nested in many stages.
- If the conjecture is true, nested $`\Pi^1_2`$ comprehension would be placed in "a chain in row 1 under one root in row 2". This is the form of $`S(2,1)[n]`$, and it agrees with $`\theta = \omega`$ (finite-length Σ₁ chains) of §3.1 (a). However, neither machine has a mechanism that calls values of rank 3 through the connections in row 1. Such a mechanism needs to be designed anew.
- For $`n = 1`$, hzyhhzy's upper bound $`p_1 \le \beta_2`$ is exact. If $`p_2 < \beta_3`$ holds at $`n = 2`$ as conjectured, this point is a candidate for the place to fix.

(B) For $`\rho(S(2,1)) \le p_2`$, $`\Pi^1_2\text{-}\mathsf{CA}_0 \vdash \mathrm{WF}(\downarrow S(2,1)[n])`$ is needed for each $`n`$. To show it in the form of chapter 3 of the guide, one builds a frame of labels and shows the finite reflection principle for that frame.

- The material exists. In $`\Pi^1_2\text{-}\mathsf{CA}_0`$, finite-length Σ₁ chains are expected to be obtained (the table in §6.2).
- What is missing is the frame of labels. Both the row relations of the guide and hzyhhzy's "row $`r`$ ↦ $`\Sigma_{r+1}`$-elementarity" assign, uniformly, stronger relations to higher rows. Therefore Σ₁ alone can handle only one row.
- Under Hunter's estimate (§3.1 (b)) and the analogy of §3.1 (e), $`S(2,1)[n]`$ corresponds to a Σ₁ chain of length about $`n`$. To match this, a frame is needed that changes the meaning of the row-1 edges depending on "whether they are under the same root in row 2". Then the finite reflection principle (condition (d) of §5) must be shown for that frame.

**Comparison with the case of 1 row.** The material [proof of ‖PA‖ ≤ ‖PrSS‖](https://github.com/koteitan/guide-of-z2-eq-bm4/tree/main/misc/pa-leq-prss) in the misc part of the guide treats the same problem with 1 row. It shows stages 1, 2 and 4 for PA and the primitive sequence system (BMS with 1 row), and leaves Assumption 1, which corresponds to stage 3. This is because the guide's machine uses one row for each type rank, so it cannot pass arguments with 1 row. In the case of 1 row, the conclusion $`\lvert \mathsf{PA} \rvert = \varepsilon_0 = \beta_1`$ is known to be correct by Gentzen's result. In the case of the trio, it is not even known whether the conclusion is correct.

| Inequality | The guide's method | Improvement with a fixed number of rows (§1) | What is needed for $`X = S(2,1)`$ |
|---|---|---|---|
| $`p_2 \le \rho(S(2,1))`$ | Nothing follows | $`p_2 \le \beta_3`$ | A machine that works only on arrays with one ancestor in row 2 (the nesting is placed in row 1) |
| $`\rho(S(2,1)) \le p_2`$ | Nothing follows | $`\beta_1 \le p_2`$ | A frame of labels that can handle $`S(2,1)[n]`$ with Σ₁ chains only |

### 6.4 Investigation of (A): can values of rank 3 be handled in arrays whose row 2 has depth 1

We examined (A) of §6.3 in terms of hzyhhzy's machine ($`V = 3`$. Ranks 1 to 3 are placed in rows 0 to 2).

**Conclusion.** With the method that places the records of rank-3 values in columns whose bottom row is 0, calls of rank-3 values and the allocation of arguments for the calls can be done inside $`\downarrow S(2,1)`$. However, the rank-2 values that can be passed when a record is called are limited to the values in the "region" of that record and the values before the record. This restriction follows directly from the definition of the array. It is not known whether derivations of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ can be executed under this restriction.

**Where hzyhhzy's machine uses the depth of row 2.** Row 2 is the top row of an array with 3 rows.

| Place | Requirement | Source |
|---|---|---|
| Reserve chain | A top-row chain of length $`F(d)`$ consists of top-row ancestors of the live column | `Funds` in [SharedRecords.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedRecords.lean), `Chain` and `Protect` in [SharedRowAudit.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedRowAudit.lean) |
| Allocation of rank-3 values | A live rank-3 reference is a top-row ancestor of the new record and of all the reserve markers | `Single` in SharedRowAudit.lean |
| Opening a rank-3 token | The declaration marker is a top-row ancestor of both the token and the live column | `unpackPaid` in SharedRecords.lean |

In $`\downarrow S(2,1)`$, every column has at most one ancestor in row 2 (§6.3). All three places need a top-row chain of length 2 or more, so none of them can be used.

**Facts.** We checked the following facts with the program [`bottom_row_checks.py`](bottom_row_checks.py), which runs the definition of expansion directly. The targets are the 724 arrays with 3 rows obtained from $`S(2,1)[n]`$ ($`n \le 3`$) by up to 7 expansions with indices 0 to 2. The three parts of 4 also follow from Lemmas 2 and 3 of chapter 3 of the guide.

1. The states of the machine are made only by expansions from the initial array. If the initial array is $`S(2,1)[t]`$, all states are in $`\downarrow S(2,1)`$. The problem is not the values of the array. The problem is whether references can be kept as ancestor relations.
2. A column whose bottom row is 1 has exactly one row-2 ancestor. It is its row-2 parent, and its bottom row is 0. A column whose bottom row is 0 has no row-2 parent. Hence, if the bottom row of the last column is 1, then $`m_0 = 2`$ and the bad root is the row-2 parent of that column. If the bottom row is 0, then $`m_0 \le 1`$ (724 arrays).
3. $`S(2,1)[t][n]`$ forms one chain in row 1. Its bottom row is the sequence "0 followed by $`t`$ copies of 1", repeated $`n+1`$ times ($`t, n \le 3`$). The chain in row 1 becomes arbitrarily long as $`n`$ increases. What $`t`$ restricts is only the number of columns with bottom row 1 between columns with bottom row 0. If $`t = 0`$, then $`S(2,1)[0] = (0,0,0)(1,1,1)`$, and its ordinal position is $`\beta_2 = p_1`$.
4. A column $`c`$ whose bottom row is 0 is called a **record**. The set of columns whose row-2 parent is $`c`$ is called the **region** of $`c`$. The columns of a region have bottom row 1.
   - (i) Call: when the live column $`a`$ is in the region of $`c`$, the expansion has $`m_0 = 2`$, and the bad root is $`c`$. The new live column (the copy of $`c`$ made at the position of $`a`$) has bottom row 0. This column has as ancestors all of the following: the row-0 and row-1 ancestors of $`a`$, $`c`$, and the row-1 ancestors of $`c`$ (530 cases).
   - (ii) Allocation inside a region: suppose that the live column $`a`$ has bottom row 0, its row-1 parent $`b`$ is in the region of $`c`$, and the interval $`[b, a)`$ contains no column with bottom row 0. Then all the columns added by the expansion go into the region of $`c`$ (261 cases).
   - (iii) Opening in row 1: suppose that the live column $`a`$ has bottom row 0, and let $`b`$ be its row-1 parent. Take a column $`t`$ with $`b < t < a`$ that has $`b`$ as a row-1 ancestor and whose row-2 parent $`p`$ is at or after $`b`$. Then in $`A[1]`$, the row-2 parent of the copy of $`t`$ is the copy of $`p`$ (36 cases).

**A placement proposal.** Place the records of rank-3 values in columns with bottom row 0, and place the rank-1 and rank-2 references and the reserve in rows 0 and 1.

- By 4 (i), if the live column is in the region of a record, a rank-3 value can be called while the rank-1 and rank-2 arguments are kept.
- By 4 (ii), if there is a reserve marker in the region of a record, new arguments can be allocated there.
- By 3, $`S(2,1)[t]`$ can be the initial array of a machine in which "every region has size at most $`t`$". In hzyhhzy's machine, the length $`F(d)`$ of the top-row reserve was bounded for each derivation. In this proposal, the size $`t`$ of the regions has that role. If $`t`$ is bounded for each derivation, then $`p_2 \le \sup_t \rho(S(2,1)[t]) = \rho(S(2,1))`$.

**Obstacle.** In the situation of 4 (i), the row-1 ancestors of the live column $`a`$ form one chain, and the row-2 parent $`c`$ of $`a`$ is the most recent column with bottom row 0 on that chain. Hence the row-1 values that can be passed as arguments in the expansion that calls $`c`$ are only the columns in the region of $`c`$ and the columns before $`c`$ on the chain.

- The only expansions that can call a rank-3 value while the rank-1 and rank-2 context is kept are the expansions with $`m_0 = 2`$. Expansions with $`m_0 = 1`$ do not create row-1 ancestor relations across copies (Lemma 3 of chapter 3 of the guide). Therefore, when one opens in row 1 as in 4 (iii), the rank-2 values after the axis $`b`$ are no longer visible.
- A column enters the region of $`c`$ when $`c`$ is the most recent column with bottom row 0 on the row-1 chain of that column. Hence a value made after $`c`$ can be passed to $`c`$ only if, at the time the value was made, the most recent record on the chain of the value was $`c`$. 4 (ii) shows that allocation is actually possible under this condition.
- This restriction cannot be avoided by lowering the rank. If every program of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ could be written with width 2, then hzyhhzy's upper bound argument would give $`p_2 \le \beta_2 = p_1`$, which contradicts $`p_1 < p_2`$. Hence rank-3 values that take rank-2 arguments necessarily appear.
- In nested $`\Pi^1_2`$ comprehension, the value of the defining formula of an outer set is sometimes called with an argument that is a value made inside the processing of an inner set. hzyhhzy's machine does this by using the depth of the top row. In this proposal, there is no means to do this.

**Remaining question.** Can the program made from a derivation of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ be rewritten to follow the discipline "a rank-3 value called with a new rank-2 argument is always the most recent record"? If it can, there is a prospect that the bound on the size of the regions gives $`p_2 \le \rho(S(2,1))`$. If it cannot, machines of this kind need arrays above $`S(2,1)`$. We have not determined whether that would mean that the conjecture is wrong or that it is a limit of the way the machine is built. This question was examined in §6.5.

### 6.5 Can it be rewritten to follow the discipline

We examined the remaining question of §6.4.

**Conclusion.** It was not decided whether it can be rewritten. We found the following 2 points.

1. If the same restriction is imposed one level lower, a contradiction follows. One level lower means the pair of the arrays with 2 rows (the pair sequence) and $`\Pi^1_1\text{-}\mathsf{CA}_0`$. Hence, if there is a method of rewriting, that method uses a property specific to the $`\Pi^1_2`$ level.
2. On the machine, the two levels differ in the following point. We compare the values made under a new record that reach a call of an old record.
   - In arrays with 2 rows, only values of rank 0 (the order of columns) reach it.
   - In $`\downarrow S(2,1)`$, values of rank 0 and rank 1 reach it.
   - In hzyhhzy's translation, values of rank 1 are values of the arithmetic level. Hence, at the $`\Pi^1_2`$ level, the arithmetic-level information about newly made sets reaches the old record. What does not reach it is the values of the $`\Pi^1_1`$ level (rank 2). One level lower, even the arithmetic-level information does not reach it.

**Calibration one level lower.**

- hzyhhzy's machine places the values of the defining formulas of $`\Pi^1_n`$ at rank $`V = n+1`$ and handles them in the top row (§3 of [PROOF.md](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/PROOF.md)). For $`n = 1`$, $`V = 2`$ and the top row is row 1.
- Impose the same restriction as in §6.4 (the top-row values are limited to 0, 1) on arrays with 2 rows. By the corollary (pair) of §2.2, the set of such arrays is $`\downarrow S(1,1)`$.
- Suppose that every program of $`\Pi^1_1\text{-}\mathsf{CA}_0`$ could be executed under this restriction. Then hzyhhzy's ranking would give $`p_1 \le \rho(S(1,1))`$. On the other hand, $`S(1,1) = (0,0,0)(1,1,1)[2]`$, so $`\rho(S(1,1)) < \rho((0,0,0)(1,1,1)) = \beta_2 = p_1`$. This is a contradiction.
- hzyhhzy's construction has the same form for every $`n`$. If there were a rewriting that works in the same form for every $`n`$, it would also work for $`n = 1`$, and the contradiction above would follow. Hence the rewriting for $`n = 2`$ must use a property that $`n = 1`$ does not have.

**The difference between the two levels.** In hzyhhzy's translation, the rank of a value is the maximum of the ranks of its arguments plus 1. The values of each rank represent the following.

| Rank | $`n = 1`$ ($`V = 2`$) | $`n = 2`$ ($`V = 3`$) |
|---|---|---|
| 0 | Atoms (membership receipts, etc.) | Atoms |
| 1 | Arithmetic level: declaration markers of gate sets, values of the defining formulas of gates | Arithmetic level |
| 2 | Values of the $`\Pi^1_1`$ defining formulas (top level) | $`\Pi^1_1`$ level: values of the quantifiers of the innermost set block. For example, the value of $`B(X) = \forall Z\, \neg\varphi(t,X,Z)`$ |
| 3 | None | Values of the $`\Pi^1_2`$ defining formula $`D(t) = \forall X\, \neg B(X)`$ (top level) |
| Values made under a new record that reach a call of an old record | Rank 0 | Ranks 0 and 1 |

The last row of the table follows from the following facts. Both were checked with [`bottom_row_checks.py`](bottom_row_checks.py) (Facts 5 and 6).

- **Arrays with 2 rows (Fact 6).** When the row-1 values are 0, 1, the row-1 parent of a column $`a`$ with value 1 is the most recent column with value 0 on the row-0 chain of $`a`$. This follows directly from the definition of the row-1 parent. Hence, if a column in the row-0 subtree of a new record $`c_2`$ becomes a row-0 ancestor of $`a`$, then $`c_2`$ also becomes a row-0 ancestor of $`a`$. In this case, the row-1 parent of $`a`$ is a column at or after $`c_2`$. That is, rank-1 values made under a new record do not reach a call of an old record.
- **Arrays with 3 rows (Fact 5).** The row-2 parent is the most recent column with bottom row 0 on the row-1 chain (Fact 2 of §6.4). It is not necessarily the most recent one on the row-0 chain. As an example, take the array $`(0,0,0)(1,1,1)(2,2,0)(3,3,1)(4,4,0)(5,5,0)(6,3,1)`$, obtained from $`S(2,1)`$ by expansions with indices $`1,2,2,1,1,0,1,0,0`$.
  - The row-2 parent (the old record) of column 6 is column 2.
  - Column 4 is a column with bottom row 0 (a new record), and it is not a row-1 ancestor of column 6.
  - Column 5 is in the row-1 subtree of column 4, and it is the row-0 parent of column 6.
  - By Fact 4 (i) of §6.4, the expansion that calls column 2 from column 6 keeps column 5 as a row-0 ancestor.

At both levels, values of rank $`V-1`$ do not reach it. The difference is whether rank $`V-1`$ is the arithmetic level ($`n = 1`$) or the $`\Pi^1_1`$ level ($`n = 2`$).

**Prospect.** When an old record $`c`$ is called at $`n = 2`$, what does not reach it from the new context is only the values of the $`\Pi^1_1`$ level. If the region of $`c`$ can rebuild the needed $`\Pi^1_1`$-level values from the arithmetic-level information that reaches it, the call can be done in the region of $`c`$. This has the same form as the argument on the ordinal side.

- By Shoenfield absoluteness, a $`\Pi^1_2`$ fact is a $`\Pi_1`$ fact over $`L`$.
- Suppose $`\alpha_i <_1 \alpha_n`$. If the parameters of the defining formula are in $`L_{\alpha_i}`$, then the $`\Sigma_1`$ claim $`\exists X\, \forall Z\, \neg\varphi(t,X,Z)`$ that holds at the upper level also holds at the lower level $`L_{\alpha_i}`$.
- What moves to the lower level is the claim "there is a set for which a $`\Pi^1_1`$ property holds". The proof used at the upper level does not move. The property holds again at the lower level.

For $`n = 1`$, even the arithmetic-level information does not reach the old record, so there is no corresponding means. However, this is a prospect, and it has not been checked.

**Remaining question (a restatement of the question of §6.4).** Consider the places where an old record $`c`$ is called with new arguments. At each of them, can the $`\Pi^1_1`$-level values (rank 2) among the arguments be rebuilt inside the region of $`c`$, from only arithmetic-level values (rank 1 or less)?

- The value of an argument captures the context at the time it was made. That context can contain rank-2 values under the new record and the new record itself (rank 3). To rebuild the value, a proof that does not use them is needed.
- If the values can be rebuilt, the discipline is kept, and there is a prospect that the placement proposal of §6.4 gives $`p_2 \le \rho(S(2,1))`$.
- The corresponding question for $`n = 1`$ is "can the arithmetic-level values be rebuilt". If rebuilding were always possible and the placement of §6.4 worked in the other respects, then $`p_1 \le \rho(S(1,1))`$, which contradicts the calibration.

This question was restated in §6.6. The continuations among the arguments do not need to be rebuilt.

### 6.6 Up moves and down moves

We re-examined the remaining question of §6.5 from the expansion of arrays itself.

**Conclusion.**

- There are two moves that go back and forth between the region of an old record and the new context. The down move carries values up to rank 1, and the up move carries values up to rank 2.
- Therefore a rank-2 continuation does not need to be passed to a value of an old record. The continuation stays in the new context, and when it is used, an up move returns to its copy. As far as moves are concerned, the obstacle of §6.4 is not an obstacle. However, this relies only on the fact that the needed moves are possible now. Whether the moves remain possible afterwards needs to be examined separately (§6.7).
- The remaining restriction is in opening the receipts of sets. In the region of an old record, among the sets declared in the new context, only the receipts of arithmetically defined sets can be opened. One level lower (arrays with 2 rows), in the region of an old record, the receipt of no set declared in the new context can be opened.

**Two moves.** We checked the following two moves with [`bottom_row_checks.py`](bottom_row_checks.py) (Facts 7 and 8). Both are done only with expansions and with the removal of the last column by expansions with index 0.

- **Down move (Fact 7).** Suppose that the last column $`a`$ has bottom row 0 and row-1 parent $`b`$. When $`A[1]`$ is cut at the position of $`a`$, $`a`$ is replaced by $`(a_0, b_1, b_2)`$. The new last column has the following ancestors.
  - All the row-0 ancestors of $`a`$.
  - The row-1 ancestors of $`b`$, and the row-2 parent of $`b`$.

  If the bottom row of the last column is 1, first cut $`A[1]`$ at the position of $`a`$ to change $`a`$ to $`(a_0, a_1, 0)`$ (Fact 4 (i) of §6.4. The ancestors do not change). By repeating these two operations, one can go down the row-1 chain one stage at a time. All the row-0 ancestors (rank-1 values) are kept. The row-1 ancestors (rank-2 values) above the stage reached are lost.
- **Up move (Fact 8).** Suppose that the last column $`a`$ has bottom row 1 and row-2 parent $`c`$. Choose a column $`e`$ with $`c \le e < a`$ such that $`e = c`$ or the column has $`c`$ as a row-1 ancestor. When $`A[1]`$ is cut at the position of the copy $`e'`$ of $`e`$, $`e'`$ satisfies the following.
  - It has all the row-0 and row-1 ancestors of $`a`$ as ancestors in the same rows. That is, the current context is attached.
  - For the row-$`k`$ ancestors of $`e`$ at or after $`c`$, it has their copies as row-$`k`$ ancestors ($`k = 0, 1, 2`$). That is, the context of $`e`$ comes back as copies.
  - Its bottom-row value is the same as that of $`e`$, and its row-2 parent is the copy of the row-2 parent of $`e`$.

  After the up move, the only rank-3 values that can be called are the copies of the records on the side of $`e`$. $`c`$ can no longer be called.

**Example of a round trip (Fact 9).** Take $`S(2,1)[2][1] = (0,0,0)(1,1,1)(2,2,1)(3,3,0)(4,4,1)(5,5,1)`$. Let column 0 be the old record and column 3 the new record. Column 4 is a value in the region of the new record. The following table shows only the columns after column 4.

| Operation | After column 4 |
|---|---|
| Start | $`(5,5,1)`$ |
| Set the bottom row to 0 | $`(5,5,0)`$ |
| Down move | $`(5,4,1)`$ |
| Set the bottom row to 0 | $`(5,4,0)`$ |
| Down move | $`(5,3,0)`$ |
| Down move | $`(5,2,1)`$ |
| Set the bottom row to 0, and cut $`A[1]`$ leaving 2 columns | $`(5,1,1)(6,2,1)`$ |
| Up move ($`e`$ = column 4) | $`(5,1,1)(6,2,0)(7,3,1)(8,4,1)(9,5,0)(10,6,1)`$ |

- After the third down move, the row-2 parent of the last column $`(5,2,1)`$ is column 0. That is, the last column has entered the region of the old record. Its row-0 parent is column 4.
- The next operation makes a new value $`y`$ = column 5 $`(5,1,1)`$ in the region of the old record.
- Column 10 after the up move is the copy of column 4. The following hold for column 10.
  - Its row-2 parent is column 9, which is the copy of the new record.
  - It has $`y`$ as a row-1 ancestor.
  - It has column 4 as a row-0 ancestor.

  That is, after returning to the copy of the new context, the rank-2 value $`y`$ made in the region of the old record can be used.

**Review of the obstacle of §6.4.** hzyhhzy's translation is in continuation-passing style. When the rank-3 value $`D(t)`$ is called, the rank-2 argument $`B(X)`$ is a continuation, and it is used only by being called. So we do the following.

- Keep $`B(X)`$ in the new context, and remember only its position. The position is a rank-0 reference, and it remains after every expansion.
- Move into the region of the record $`c`$ of $`D(t)`$ by down moves, and execute the body of $`D(t)`$ there. When the body calls $`B(X)`$, move from the region of $`c`$ to the copy of $`B(X)`$ by an up move. The up move carries the values of rank 2 or less made by the body.
- The up move can be used when $`B(X)`$ is in the row-1 subtree of $`c`$. It is enough that the new context has $`c`$ on its row-1 chain.

Hence, as far as moves are concerned, the "rebuilding of rank-2 arguments" of §6.5 is not needed for continuations.

**Remaining restriction: opening receipts.** In hzyhhzy's machine, when the receipt of a set declared by a defining formula of rank $`r`$ is opened, the declaration marker must be an ancestor in virtual row $`r`$ (physical row $`r-1`$) of both the receipt and the live column (`unpackPaid` in [SharedRecords.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedRecords.lean)). The down move carries only row-0 ancestors. Hence what can be opened in the region of an old record is as follows.

| Definition of a set declared in the new context | 3 rows ($`\downarrow S(2,1)`$) | 2 rows ($`\downarrow S(1,1)`$) |
|---|---|---|
| Arithmetic (rank 1, the marker is in physical row 0) | Can be opened | Cannot be opened (Fact 6) |
| One below the top level ($`\Pi^1_1`$ with 3 rows, rank 2) | Cannot be opened | Not applicable |
| Top level ($`\Pi^1_2`$ with 3 rows, $`\Pi^1_1`$ with 2 rows) | Cannot be opened | Cannot be opened |

When information about a set that cannot be opened is needed, move to the copy of the new context by an up move and open it there. Then the rank-3 values that can be called are the copies of the records on the new side, and the old record $`c`$ cannot be called. Only the part of rank 1 or less of the obtained information can be brought back to the region of $`c`$.

**Remaining question (a restatement of the question of §6.5).** Can the program made from a derivation of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ be reordered into the following form?

- The part executed in the region of an old record (the body of an old $`\Pi^1_2`$ value) does not open, at that place, the receipts of sets defined by $`\Pi^1_1`$ or $`\Pi^1_2`$ in the new context.
- The needed information is fetched by up moves and brought back in a form of rank 1 or less.

Notes:

- Prospect on the ordinal side: what moves to the lower level by Σ₁ reflection is the arithmetic-level information and the claims of existence of sets. The sets defined at the upper level do not move themselves. The form of the reordering agrees with this.
- With 2 rows, even the receipts of arithmetic sets cannot be opened. By the calibration (§6.5), no reordering works with 2 rows. The difference between the two levels is that the arithmetic sets that cannot be opened with 2 rows can be opened with 3 rows.
- Not checked:
  - Whether the other parts of hzyhhzy's machine (the reserve chain `Funds`, and the protection of high references `Protect`) can be rebuilt with these moves.
  - Whether, when a body is executed in the region of a record, the size of the region given by $`t`$ of $`S(2,1)[t]`$ is enough.

This question was examined in §6.7.

### 6.7 Is reordering needed

We examined the remaining question of §6.6 from the types of hzyhhzy's program.

**Conclusion.**

1. Reordering is not needed. In hzyhhzy's program, the situation where a body executed in the region of an old record opens the receipt of a set defined by $`\Pi^1_1`$ or $`\Pi^1_2`$ in the new context does not occur. Hence the remaining restriction of §6.6 has no effect on this program.
2. The difference from one level lower can also be stated from the same point of view. The only values that take markers as arguments are the values of the innermost block (rank 2). For $`n = 1`$, those are the top-level values, and in arrays with 2 rows, the argument markers (rank 1) cannot be carried to the region of an old record. For $`n = 2`$, the top-level values (rank 3) do not take markers as arguments.
3. However, 1 and §6.6 are not evidence for $`p_2 \le \rho(S(2,1))`$. Both use only the fact that the needed moves are possible now. This kind of argument works regardless of the ranks of the values, so if it is applied to $`\Pi^1_4\text{-}\mathsf{CA}_0`$, it gives the false inequality $`p_4 \le \rho(S(2,1))`$. What decides the question is that the needed moves remain possible afterwards, that is, the room left in the array. In hzyhhzy's machine, the reserve chain (`Funds`) guaranteed this. What corresponds to this in $`\downarrow S(2,1)`$ has not been examined yet.

**Types of arguments.** The types of the values of hzyhhzy's program and the types of their arguments are as follows. The base types are in Goucher's [IntrinsicDescriptor.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Source/IntrinsicDescriptor.lean) and [IntrinsicQuantified.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Source/IntrinsicQuantified.lean). `clash` and `gates` were added by hzyhhzy in [fork-edits.json](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/fork-edits.json).

| Type of the value | Rank | Arguments |
|---|---|---|
| Continuation `kont`, implication `proc`, universal `all` (Goucher's types) | Depends on the type | Values and continuations. No markers |
| Values of an outer block `clash`. For example, $`D(t) = \forall X\, \neg B(X)`$ of §6.5 | Inner rank + 1 | Two values of the inner block. No markers |
| `five` (hzyhhzy's type) | Maximum of the argument ranks + 1 | Five values. No markers |
| Values of the innermost block `gates`. For example, $`B(X)`$ of §6.5 | 2 | The declaration marker of a gate set (rank 1) and a receipt of the root atom (rank 0) |

`Blocks.compile` in [ProjectiveBlocks.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/ProjectiveBlocks.lean) maps the innermost block to `gates`, and maps each block outside it, one at a time, to `clash`. Hence the values of the defining formulas of $`\Pi^1_n`$ are `gates` (rank 2) for $`n = 1`$, and `clash` (rank $`n+1`$) for $`n \ge 2`$.

**Scope of markers.** The variables that the body of a value can use are only its arguments and the variables captured when the value was made ([chapter 5 of the guide](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/en/05-bm4-lower-calculus.md), Definitions 5 to 7. The capture of `alloc`). Hence the markers that a body can use are limited to the following 3 kinds.

- (i) Markers that were declared before the value was made and were captured.
- (ii) Markers received as arguments. By the table above, these are only the rank-1 markers that the values of `gates` receive.
- (iii) Markers that the body declares itself. For example, in the rule that handles the receipts of the $`\Pi^1_2`$ set $`Y = \{ t \mid D(t) \}`$ (`inspectParent` in [ProjectiveMarkers.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/ProjectiveMarkers.lean)), the body of $`D(t)`$ declares the $`\Pi^1_1`$ set $`Y_X = \{ s \mid \forall Z\, \neg\varphi(s,X,Z) \}`$ for the received $`X`$. Then it packs the received $`B(X)`$ into a receipt of $`t \in Y_X`$ and passes it to the continuation. The marker of $`Y_X`$ is of kind (iii).

In the placement of §6.4, a rank-3 value is a record $`c`$, and its body is executed in the region of $`c`$. Each marker usable in the region of $`c`$ is one of (i) a marker older than $`c`$, (ii) a rank-1 marker, and (iii) a marker declared inside the region. The markers of the $`\Pi^1_1`$ and $`\Pi^1_2`$ sets declared in the new context are none of these. Hence the situation where their receipts are opened in the region of $`c`$ does not occur.

What enters the region of $`c`$ from the new context is only the names of sets and the arguments of calls. The only markers among the arguments are the rank-1 markers of (ii). For example, when $`D(t)`$ is called, $`X`$ and the rank-2 value $`B(X)`$ enter. $`B(X)`$ is a value that is only called. As in §6.6, it is referred to by its position and can be called by an up move. The argument for calling $`B(X)`$ is the marker (rank 1) of a gate set declared in the region of $`c`$, and it can be carried by the up move.

**Difference from one level lower.** For $`n = 1`$, the value of an old $`\Pi^1_1`$ record $`c`$ is `gates`. The marker of the gate set that is its argument is declared by the caller in the new context. Apart from being passed as an argument of a call, a marker is used only by the instructions that pack receipts and the instructions that open them. Hence the body of $`c`$ receives this marker in order to open the receipts of the gate set. To open them, the marker must be a row-0 ancestor of the column in the region of $`c`$. In arrays with 2 rows, the row-0 values made under a new record do not reach the region of an old record (Fact 6 of §6.5). For $`n = 2`$, the `gates` values that receive markers have rank 2 and are not top level.

| | $`n = 1`$ (2 rows) | $`n = 2`$ (3 rows) |
|---|---|---|
| Type of the top-level values | `gates` | `clash` |
| Markers that the top-level values receive as arguments | Rank-1 markers | None |
| Can those markers be carried to the region of an old record | Cannot be carried (Fact 6) | Not applicable |

**Moves alone do not decide it.** We checked the following fact with [`bottom_row_checks.py`](bottom_row_checks.py) (Fact 10).

- **Move to $`e`$ (Fact 10).** Let $`a`$ be the last column, and let $`e \lt a`$ be a column in the same row-1 tree as $`a`$. Repeat down moves (Fact 7), and stop at one of the following.
  - The previous down move was the down move (Fact 7) for the row-1 parent $`b = e`$. Then the last column is $`(a_0, e_1, e_2)`$, and it has the row-1 ancestors and the row-2 parent of $`e`$.
  - For the row-2 parent $`r`$ of the last column, $`e = r`$ or $`r`$ is a row-1 ancestor of $`e`$. Then move to the copy of $`e`$ by an up move (Fact 8).
  - The last column has bottom row 0, and its row-1 parent $`r`$ is a row-1 ancestor of $`e`$. Then cut $`A[1]`$ at the position of the copy of $`e`$ (the same expansion as in Fact 4 (iii) of §6.4).

  In every case, the last column has all the row-0 ancestors of $`a`$. If it stopped with an up move, it also has the row-0 to row-2 ancestors of $`e`$ (the copies of the ancestors at or after $`r`$, and the ancestors before $`r`$ themselves). The axis $`r`$ itself also remains as an ancestor (in row 1 for an up move in row 2, and in row 0 for an up move in row 1). This was checked on 6544 pairs from the 724 arrays. The breakdown is 1765 pairs that stop with a down move, 3402 pairs with an up move in row 2, and 1377 pairs with an up move in row 1. An $`e`$ in a different row-1 tree (6 pairs) cannot be reached.

By Fact 10, a value in the same row-1 tree as the live column can be called from the current state by moves, as long as its position is known. What can be carried is values of rank 1 or less, and positions. §6.6 and Conclusion 1 above use only "can be called" in this sense.

Suppose that the machine works with only this. Then all values can be referred to by position, and all calls can be done by the moves of Fact 10. Values packed into receipts can also be called by the same moves, so markers do not need to be placed as ancestors either. This argument does not use the ranks of values, so it works in the same way for programs of $`\Pi^1_4\text{-}\mathsf{CA}_0`$ with width $`V = 5`$, and hzyhhzy's ranking gives $`p_4 \le \rho(S(2,1))`$. On the other hand, hzyhhzy's lower bound gives $`\beta_3 \le p_4`$, and since $`S(2,1)`$ is an array with 3 rows, $`\rho(S(2,1)) \lt \beta_3`$. This is a contradiction.

Hence the fact that the moves are possible now is not enough. What is missing is that the needed moves remain possible afterwards. Each move makes the array strictly smaller, so if moves continue, a state can be reached where a needed move is not possible. In hzyhhzy's machine, an invariant that each state satisfies guaranteed this. There is a reserve chain of length $`F(d)`$ among the top-row ancestors of the live column, and each instruction preserves this condition (`Funds`, `Protect`, `Single` in the table of §6.4). $`\downarrow S(2,1)`$ has no top-row chain of length 2 or more, so a different invariant is needed.

**Remaining question.** Is there an invariant $`I_d`$ on the states of $`\downarrow S(2,1)`$ ($`d`$ is the remaining number of stages) that satisfies the following?

- From a state that satisfies $`I_d`$, one instruction with number of stages at most $`d`$ can be executed. The state after the execution, and the state when the value made is called later, each satisfy $`I`$ for their own number of stages.
- The initial array $`S(2,1)[t]`$ satisfies $`I_d`$ if $`t`$ is determined by $`d`$ alone.

Notes:

- If such an $`I_d`$ exists, there is a prospect that the placement and the moves of §6.4 to §6.6 give $`p_2 \le \rho(S(2,1))`$.
- One level lower, by the calibration (§6.5), there is no corresponding invariant in $`\downarrow S(1,1)`$. When building $`I_d`$, it is better to first examine where it fails with 2 rows.
- When a move makes copies, the receipts made before the copy belong to the original marker, and not to the marker of the copy. In the usage of §6.6, before going down, one makes a continuation that captures the current context, and one returns to its copy by an up move. If what is brought back is only the receipts of the old record and values of rank 1 or less, then by Fact 10 the original record remains as an ancestor under the copy. Therefore there is a prospect that those receipts can be opened, but this has not been checked.

This question was examined in §6.8.

### 6.8 The form of room: comparison of 2 rows and 3 rows

Toward the remaining question of §6.7, we compared what room is measured by in hzyhhzy's machine and in $`\downarrow S(H,1)`$ ($`H = 1, 2`$). We follow the policy of §6.7: first examine where it fails with 2 rows.

**Conclusion.**

1. The room of hzyhhzy's machine is the length $`\mathrm{space}(d)`$ of the top-row reserve chain. $`d`$ is the remaining number of stages (the grade), and it decreases by 1 each time one value is allocated. The records of top-level values are stacked as top-row ancestors. The rows below the top row have no reserve condition.
2. The room of $`\downarrow S(H,1)`$ has the opposite form to this. The form is the same for 2 rows and 3 rows.
   - Records of top-level values (columns whose top-row value is 0) can be stacked in any number below $`S(H,1)[t]`$.
   - What is restricted is the length of the chain in the row one below, inside the region of a record. The length is at most $`t+1`$, and it does not increase under expansion.
3. With 2 rows, if the top-row values are restricted to $`\{0,1\}`$, what remains is the theory $`\Pi^1_1\text{-}\mathsf{CA}_0^-`$, in which set parameters are removed from the top-level comprehension. The ordinals of the two agree. Taking the same form with 3 rows gives Arai's theory. §4 regards this theory as too small. Hence, if the conjecture is true, the form for 2 rows does not carry over to 3 rows.
4. Hence what $`I_d`$ should count is not the number of records. It is the nesting depth of the rank-2 values placed between records. A new argument that bounds this depth by the size of the derivation is needed. hzyhhzy's grade could be a clue for this, but this has not been checked.

**The room of hzyhhzy's machine.** The following can be read from [SharedRowAudit.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedRowAudit.lean) and [SharedRecords.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedRecords.lean).

- Each record has a top-row chain of length $`\mathrm{space}(d)`$ that depends on its grade $`d`$ (the remaining number of stages) (`Funds` of `Paid.record`). $`\mathrm{space}(0) = 0`$ and $`\mathrm{space}(d+1) = 2\,\mathrm{space}(d) + 4`$. This is $`F`$ of §6.4.
- The instruction that allocates one value (`prepare` in [SharedAllocation.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedAllocation.lean), which uses `single` inside) makes the following 3 things from a chain of length $`\mathrm{space}(d+1)`$, regardless of the rank of the value.
  - One position for the new record.
  - A chain of length $`\mathrm{space}(d)`$ for its body.
  - A chain of length $`\mathrm{space}(d)`$ for the continuation. Every position of this chain has the new record as a top-row ancestor (`runGuard`). When a top-level value has been allocated, the continuation can call this new record directly as a top-row ancestor.
- The instruction that allocates several values at once (`prepareMany`, which uses `many` inside) makes any number of records of non-top-level values at once. These records share the first half of the old chain, so they do not use new positions in the top row. With this instruction too, the grade of the continuation goes down from $`d+1`$ to $`d`$.
- Live high references are kept as top-row ancestors of all the positions of the remaining reserve (`Protect`). Therefore old high values can be called directly from both the body of a new record and the continuation.
- As the comment of `Protect` says, the rows below the top row are handled by the usual rule. The usual rule is that a new column also has, as ancestors, the ancestors of the old live column. The rows below the top row have no reserve condition.

**The room of $`\downarrow S(H,1)`$.** For a column $`x`$ in the region of a record $`c`$, the number of the following columns is called the **depth** of $`x`$. The columns counted are $`x`$ itself and the ancestors of $`x`$ in the row one below (row 1 with 3 rows, row 0 with 2 rows) that are after $`c`$. The maximum of the depths of the columns of the region is called the **depth of the region** of $`c`$. We checked the following facts with [`bottom_row_checks.py`](bottom_row_checks.py).

- **Fact 11 (the form lowered by one row).** $`S(2,1)[t][n]`$ is obtained from $`S(1,1)[t][n]`$ by replacing each column $`(a,b)`$ by $`(a,a,b)`$ ($`t, n \le 4`$). Here $`S(1,1)[t] = (0,0)(1,1)(2,1)\cdots(t+1,1)`$. That is, the records and regions of 2 rows form the same pattern as with 3 rows, one row lower.
- **Fact 12 (depth of a region).** For the arrays (with at most 16 columns) obtained from $`S(H,1)[t]`$ ($`H = 1, 2`$, $`1 \le t \le 3`$) by up to 6 expansions with indices 0 to 3, the following hold.
  - The depth of the region of every record is at most $`t+1`$.
  - No expansion increases the maximum of the depths of the regions (5796 expansions each for 2 rows and for 3 rows).
  - Among the ancestors in the row one below of the last column of $`S(H,1)[t][n]`$, there are $`n+1`$ records. The depth of every region is $`t`$ ($`n \le 4`$).
- **Fact 13 (recovery of depth).** The last column of $`S(2,1)[t][n]`$ ($`t \le 4`$, $`n \le 3`$) is at depth $`t`$ in the region of the most recent record.
  - If the most recent record is called from there ($`A[2]`$), the depth of the new region is $`t-1`$.
  - Instead, move into the region of the previous record, and then call that record. To move there, perform down moves (Fact 7) and the operation that sets the bottom row to 0, $`2t+1`$ times in total. In this case, a region of depth $`t`$ is made.

From Facts 12 and 13, the following is found about the room of $`\downarrow S(H,1)`$.

- The number of records of top-level values is not room. Records can be stacked in any number, so their nesting is not restricted.
- What is room is the depth of the regions. Inside the region of a record, the chain in the row one below can be extended only up to depth $`t+1`$. The depth of regions does not increase under expansion, so longer chains are limited to the ones that have records between their parts.
- If the most recent record is called from the deepest position, the depth of the region decreases by 1. If one goes down into the region of an old record and then calls that record, the depth comes back. However, the down moves lose the rank-2 values above the stage reached (Fact 7).

| | hzyhhzy's machine | $`\downarrow S(H,1)`$ (the placement of §6.4) |
|---|---|---|
| What represents room | The length $`\mathrm{space}(d)`$ of the top-row reserve chain | The depth of the region of a record (at most $`t+1`$, Fact 12) |
| Records of top-level values | Stacked as top-row ancestors. The number that can be stacked is at most the length of the top-row chain | Stacked on the chain in the row one below. The number is not restricted (Fact 12) |
| Chain in the row one below the top row | No reserve condition | At most $`t+1`$ between records (Fact 12) |
| Calling old high values | Called directly as top-row ancestors | Called by down moves and up moves (Facts 7, 8, 10) |

**Calibration with 2 rows.**

- $`\rho(S(1,1)) = \psi_0(\Omega_2)`$, and this is the Bachmann–Howard ordinal (according to the table of the Googology Wiki. The part on the pair sequence does not have the "unproven" note that the part on the trio sequence has).
- According to §1 and §7 of Freund's lecture notes [arXiv:2204.09321](https://arxiv.org/abs/2204.09321), the Bachmann–Howard ordinal is the proof-theoretic ordinal of $`\Pi^1_1\text{-}\mathsf{CA}_0^-`$ and of $`\mathsf{ID}_1`$. $`\Pi^1_1\text{-}\mathsf{CA}_0^-`$ is the theory obtained from $`\mathsf{ACA}_0`$ by adding the comprehension axioms for $`\Pi^1_1`$ formulas that contain no set variables. These formulas may contain number variables.
- On the other hand, $`\rho((0,0,0)(1,1,1)) = \beta_2 = \lvert \Pi^1_1\text{-}\mathsf{CA}_0 \rvert`$ (§1).

Hence, with 2 rows, in terms of ordinals, restricting the top-row values to $`\{0,1\}`$ corresponds exactly to removing set parameters from the top-level comprehension ($`\Pi^1_1`$).

On the machine side, this agrees with the following. Even with 2 rows, records can be stacked in any number (Fact 12). But to use the receipt of an old $`\Pi^1_1`$ set in the new context, the value of the old record (`gates`) must be called. Its argument is the marker (rank 1) of a gate set declared in the new context. With 2 rows, that marker cannot be carried to the region of the old record (the table of §6.7, Fact 6). Hence the process that defines a new $`\Pi^1_1`$ set with an old $`\Pi^1_1`$ set as a parameter cannot be done with stacked records.

**A naive analogy with 3 rows.** If the form for 2 rows is moved directly to 3 rows, the result is the following theory. The comprehension of the level one below ($`\Pi^1_1`$) has parameters, and the comprehension of the top level ($`\Pi^1_2`$) has no parameters.

```math
\Pi^1_1\text{-}\mathsf{CA}_0 + (\Pi^1_2\text{-}\mathsf{CA})^-
```

Over $`\mathsf{ACA}_0`$, parameter-free $`\Pi^1_2`$ comprehension and parameter-free $`\Sigma^1_2`$ comprehension are equivalent (take complements). Hence this is Arai's theory $`\Sigma^{1-}_2\text{-}\mathsf{CA} + \Pi^1_1\text{-}\mathsf{CA}_0`$, and its ordinal is $`\psi_\Omega(\Omega_{\mathbb{S}+\omega})`$ (Theorem 1.5 of [arXiv:2208.12944](https://arxiv.org/abs/2208.12944)).

- §4 considers, under Hunter's estimate, that this ordinal is smaller than $`\rho(S(2,1))`$.
- If the conjecture $`p_2 = \rho(S(2,1))`$ is true, then with 3 rows, the parameters of the top-level comprehension remain even when the top-row values are restricted to $`\{0,1\}`$. That is, the form for 2 rows does not carry over to 3 rows.
- Conversely, if the form for 2 rows carries over to 3 rows, then $`\rho(S(2,1))`$ equals the ordinal of Arai's theory. This contradicts the judgment of §4 and Hunter's estimate. With the current material, it cannot be decided which is correct.
- On the machine, the point where 3 rows differ from 2 rows is, as seen in §6.6 and §6.7, that an old record can be called from the body of a new record. The top-level values `clash` do not take markers as arguments. Rank-2 arguments can be referred to by position and called by up moves.

**What $`I_d`$ counts.** By Fact 12, it is meaningless for $`I_d`$ to count the number of records. What should be counted is the nesting depth of the rank-2 values placed between records on the row-1 chain of the live column. To build $`I_d`$, the following two are needed.

- (a) When the program made from a derivation of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ is executed in a certain way, the nesting depth of the rank-2 values between records stays at most $`G(d)`$, which is determined by $`d`$ alone. Then take $`t = G(d)`$.
- (b) When one goes down into the region of an old record to recover depth (Fact 13), the rank-2 values that are lost (Fact 7) are only values that can be restored by up moves (Facts 8, 10).

(a) and (b) use the placement of §6.4. This is the placement that puts rank-3 values in records, rank-2 references in row 1, and rank-1 references in row 0. This argument uses the ranks of values, so it is not an "argument that works regardless of rank" in the sense of §6.7.

**Clue: grades.** In hzyhhzy's machine, each time a value is allocated, the grade of the continuation decreases by 1 (`prepare` and `prepareMany` make a reserve of grade $`d`$ from a reserve of grade $`d+1`$). Hence the number of allocations that can be done in succession without a call between them is at most the number of grades. In the placement of §6.4, if calling a rank-2 value returns the depth in the region to the depth of the record of that value, then the depth between records is bounded by the grade, and there is a prospect that (a) follows. The following 2 points have not been checked.

- That when a value is called, its body is executed at the grade of the record of that value (`Paid.funds` gives a reserve of the grade of the record, but we have not read the rules for calls).
- How the depth changes under an expansion that calls a rank-2 value inside a region.

With 2 rows, what corresponds to (a) is to bound the nesting depth of the rank-1 values (the arithmetic level) between records. With 2 rows, even if (a) holds, an old record cannot be called with new arguments, so the parameters of the top-level comprehension cannot be handled. This agrees with the calibration with 2 rows.

**Remaining question.** Do (a) and (b) hold? In particular, in hzyhhzy's translation, how deeply can rank-2 values (the values of `gates`, the continuations that take rank-1 values as arguments, etc.) be nested without a call of a rank-3 value between them? hzyhhzy's machine does not restrict the depth of the rows below the top row, so hzyhhzy's proof does not give an upper bound on this depth.

Notes:

- The recovery of depth in Fact 13 was checked only for the previous record. Whether depth can be recovered any number of times has not been checked. The values lost at each recovery have not been examined either, except the rank-2 values lost in Fact 7.
- The calibration with 2 rows is the agreement of the ordinals. It has not been checked that the 2-row machine can execute programs of $`\Pi^1_1\text{-}\mathsf{CA}_0^-`$.

This question was examined in §6.9.

### 6.9 What corresponds to the grade

We examined the two points that §6.8 ("Clue: grades") left unchecked. From the result, we built inside $`\downarrow S(2,1)`$ something that corresponds to hzyhhzy's grade.

**Conclusion.**

1. In hzyhhzy's machine, calling a value returns to the state at the time the value was made. The body runs at the grade of the value, and the environment consists only of the arguments and the values captured when the value was made.
2. In $`\downarrow S(H,1)`$ ($`H = 1, 2`$), the same holds for depth.
   - Expansion creates no depth. Every column made by an expansion is a copy of a column of the bad part and has the same depth as that column (Facts 14, 15).
   - When an up move goes to the copy of a column $`e`$, the part of the region of $`e`$ before $`e`$ comes back as a copy (Fact 16).
3. Pairs of columns of depths 1 and 2 can be laid out in advance in the region of a record (Fact 19). These pairs play the role of hzyhhzy's reserve chain. Each time a value is made, the number of usable pairs drops by 1, and calling a value restores the number to what it was when the value was made (Fact 20). This construction needs only $`t = 2`$.
4. Therefore Conclusion 4 of §6.8 must be revised. The depth between records can be supplied by the initial array, so it is not an obstacle. On the other hand, the construction of 3 does not use the ranks of values. By the argument of §6.7, no construction that does not use ranks can execute every instruction. So the construction of 3 must fail at some instruction not covered by Fact 20. We have not yet found where.

**Calls in hzyhhzy's machine.** The following can be read from [SharedRecords.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Upper/SharedRecords.lean).

- The reserve of a state is a top-row chain whose length depends on the grade `q.fuel` of the state (`AtState`).
- The proof `callPaid` for the instruction that calls a value builds the reserve after the call from the reserve of the record of the called value. That reserve is the `Funds` of the grade `target.value.grade` of the value. Hence the body runs at the grade of the value.
- The same proof treats the environment after the call as the concatenation of the arguments (`xs`) and the values captured by the record of the value (`child`) (`appendPaid`).
- When a value is allocated, both the grade of the continuation and the grade of the value are 1 less than the grade before the allocation (§6.8). Hence a value made in the body of a value $`v`$ has a smaller grade than $`v`$. When values are made in the body of a value again and again, the nesting depth does not exceed the initial grade.

**Facts about depth.** We checked the following facts with [`bottom_row_checks.py`](bottom_row_checks.py). For Facts 14, 15 and 17, the arrays are the 724 arrays of §6.4 for 3 rows, and the same arrays as Fact 12 for 2 rows.

- **Fact 14 (expansion creates no depth).** The depth of a column made by an expansion does not exceed the largest depth of the columns before the last column (8688 expansions in 2 and 3 rows together). This is stronger than "the largest depth of a region does not increase" of Fact 12. The last column, which the expansion removes, is not among the columns compared.
- **Fact 15 (copies keep depth).** Let $`a`$ be the last column and $`u`$ the bad root, and call the columns $`[u, a)`$ from $`u`$ up to just before $`a`$ the bad part. A column made by an expansion is a copy of a column $`x`$ of the bad part, and its value in row $`H`$ is that of $`x`$. When $`x`$ is in the region of a record $`c`$, the depth of the copy equals the depth of $`x`$. The copy lies in the region of the copy of $`c`$ in the same copy if $`c \ge u`$, and in the region of $`c`$ if $`c \lt u`$ (32466 columns).
- **Fact 16 (the up move restores the region).** Let the last column $`a`$ have value 1 in row 2 and row-2 parent $`c`$. Take a column $`e \lt a`$ with value 1 in row 2 that has $`c`$ as a row-1 ancestor, and go to the copy $`e'`$ of $`e`$ by an up move (Fact 8). Then the depth of $`e'`$ equals the depth of $`e`$. Moreover, the depths of the columns of the region of $`e'`$ before $`e'`$ agree, with multiplicity, with the depths of the columns of the region of $`e`$ before $`e`$ (3 rows, 1011 pairs).
- **Fact 17 (copies keep the capacity of a record).** The largest depth of the columns of the region of a record $`c`$ other than the last column (0 if there are none) is called the **capacity** of $`c`$.
  - After an expansion, the capacity of each record before $`a`$ is unchanged.
  - The capacity of a copy of a record $`r`$ of the bad part equals the capacity of $`r`$. In the copy attached last, however, it may be 1 less, because the new last column is not counted.
  - We checked 52665 records; 696 of them had capacity 1 less. This is the case in Fact 13 where calling the newest record gives depth $`t-1`$.
- **Fact 18 (slack at the start).** For a column $`x`$ of the region of a record $`c`$, the largest depth of the columns of the region of $`c`$ before $`x`$ (0 if there are none) minus the depth of $`x`$ is called the **slack** of $`x`$. The slack of the last column of $`S(2,1)[t]`$ is $`-1`$. Each time we set the bottom row to 0 and make one down move, the slack increases by 1. After $`t`$ times, the last column has depth 1 and slack $`t-1`$ ($`1 \le t \le 4`$).

Fact 16 says about depth and slack the same thing as Conclusion 1. Going back to the column $`e`$ of a value by an up move makes both the depth and the slack those of $`e`$. A down move increases the slack, at the cost of losing the rank-2 values above the level it goes down to.

**Reserve pairs.** Consider a column $`e`$ of depth 1 in the region of a record $`c`$ such that the next column $`e+1`$ is a column of depth 2 in the same region and a row-1 child of $`e`$. These two columns are called a **reserve pair**.

- **Fact 19 (laying out reserve pairs).** From $`S(2,1)[t]`$ ($`2 \le t \le 4`$), go down to depth 2 by down moves, set the bottom row to 0, and expand with index $`n`$ ($`1 \le n \le 3`$). The only record of the resulting array is column 0. The depths of the columns of its region are $`1, 2, \ldots, t`$ repeated $`n+1`$ times. This expansion is Fact 4 (ii) of §6.4 (allocation inside a region), and it makes $`n+1`$ reserve pairs.
- **Fact 20 (making and calling values with reserve pairs).** From the array of Fact 19 ($`t = 2, 3`$, $`n = 3`$), we did the following three steps in order.
  - Make a value. Let $`a`$ be the last column. Take the newest reserve pair $`(e, e+1)`$ before $`a`$, and go to the copy of $`e+1`$ by an up move. The copy $`v`$ of $`e`$ is the new value.
    - Both $`v`$ and the new last column have every row-0 and row-1 ancestor of $`a`$ (Fact 8). That is, $`v`$ captures the current context, and the continuation keeps the current context.
    - $`v`$ is a row-1 ancestor of the new last column.
    - The number of reserve pairs before the new last column is 1 less than the number before $`a`$. The number of reserve pairs before $`v`$ is the same.
  - Make another value $`v_2`$ in the same way. The new last column has both $`v`$ and $`v_2`$ as row-1 ancestors.
  - Call $`v`$. Go to $`v`$ by the move of Fact 10. The move stops at the down move over $`v`$, and the last column has the row-1 ancestors and the row-2 parent of $`v`$. The slack and the number of reserve pairs before it equal those of $`v`$. Every row-0 ancestor (the values of rank 1 or less) is kept.

**Correspondence with the grade.**

| | hzyhhzy's machine | Reserve pairs (Facts 19, 20) |
|---|---|---|
| Where the reserve is | A chain in the top row (row 2) | Reserve pairs in the region of a record (row 1) |
| Making a value | Splits the chain into a new record, the body and the continuation. The grade drops by 1 | Goes to the copy of a reserve pair. The reserve pairs before the value and before the continuation drop by 1 |
| Calling a value | Returns to the reserve of the record of the value (`callPaid`) | The part before the value comes back as a copy (Fact 16) |
| Sharing between the body and the continuation | The chain is split in two, so $`\mathrm{space}(d+1) = 2\,\mathrm{space}(d) + 4`$ | The body and the continuation receive copies of the same reserve pairs, so the number does not grow |
| Ranks of values | The rank decides the row used | Not used |

The number of reserve pairs drops by 1 each time a value is made, and calling a value restores the number to what it was when the value was made. The nesting depth of values does not exceed the initial grade $`d`$ (Conclusion 1), so for the instructions that make and call values alone, $`d`$ reserve pairs suffice. For these two instructions, (a) and (b) of §6.8 can be answered as follows.

- (a) The depth of the live column can be kept at 2 or less. No argument that bounds the depth between records by the derivation is needed.
- (b) The rank-2 values lost by the move are values that do not enter the environment after the call. The environment after the call consists only of the arguments and the captured values (Conclusion 1), and the arguments of a rank-2 value have rank 1 or less. Values of rank 1 or less remain after the move as row-0 ancestors (Facts 10, 20). The captured values come back as ancestors of the column where the move ends.

**Consequence of not using ranks.** The construction with reserve pairs does not change the rows used according to the ranks of values. If a construction that does not use the ranks of values could execute every instruction, then, as in §6.7, programs of $`\Pi^1_4\text{-}\mathsf{CA}_0`$ of width $`V = 5`$ could also be executed below $`S(2,1)[2]`$. Then hzyhhzy's ranking would give $`p_4 \le \rho(S(2,1)[2]) \lt \beta_3 \le p_4`$, a contradiction. Hence this construction fails at some instruction not covered by Fact 20.

**Remaining question.** At which instruction does the construction with reserve pairs fail? The candidates are the following instructions, which Fact 20 does not cover (the instructions are defined in [Chapter 5 of the guide](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/en/05-bm4-lower-calculus.md)).

- The instruction that makes the record of a rank-3 value, and the instruction that calls a record. In particular, calling a record that receives rank-2 arguments.
- The set instructions (`fresh`, `pack`, `unpack`). In hzyhhzy's machine, opening a receipt requires the declaration marker to be an ancestor of both the receipt and the live column (§6.6).
- The instructions that receive answers from the oracle (`first`, `next`).

The same question arises one level lower. If the construction with reserve pairs can be made in 2 rows, then by the calibration (§6.5) it must also fail at some instruction in 2 rows. According to §6.7, what does not work in 2 rows is carrying the marker received by the top-level value `gates` to the region of an old record. This concerns the set instructions. It is best to identify first the instruction that fails in 2 rows, and then compare what the same instruction does in 3 rows.

Notes:

- Fact 20 was checked only on one example. It has not been shown that the instructions that make and call values can be carried out in this form from every state.
- Facts 14, 15 and 17 were also checked in 2 rows. Facts 16, 18, 19 and 20 were checked only in 3 rows. Whether the construction with reserve pairs can be made in 2 rows has not been checked.

This question was examined in §6.10.

### 6.10 Where the construction stops

We examined the remaining question of §6.9 by actually running programs on this construction.

**Conclusion.**

1. In this construction, where values are referenced by the positions of their columns, each of the 8 instructions of [Chapter 5 of the guide](https://github.com/koteitan/guide-of-z2-eq-bm4/blob/main/en/05-bm4-lower-calculus.md) becomes one of the following 3 operations.
   - Making one value (`alloc`, `fresh`, `pack`, `first`, `next`). This is the allocation of Fact 20.
   - Making several values at once (`allocBatch`). One up move with index $`n`$ makes $`n`$ values.
   - Calling a value (`call`, `unpack`). This is the move of Fact 10.
2. None of the typed programs we tried stopped. They stopped only when the reserve pairs ran out. After every call, the number of reserve pairs before the new last column equalled the grade of the called value, and the captured values were row-0 ancestors of the new last column (Facts 22, 23).
3. Untyped programs stop at a call. The move fails to reach the value when the value is in another row-1 tree than the last column. The tree splits at a row-1 up move whose axis is column 0. The number of calls before the stop hardly depends on the number of reserve pairs, and it grows with $`t`$ (Facts 21, 23).
4. By the argument of §6.7, this construction can stop even for typed programs. However, the argument of §6.7 requires it to stop only for programs made from derivations about presentations whose order type is at least $`\rho(S(2,1)[2])`$. The programs we tried are not of this kind, so the fact that they did not stop does not contradict the argument of §6.7. Experiments of this size cannot find where the construction stops.
5. Therefore we revise the question of §6.9. Every construction whose initial array is below $`S(2,1)[t_0]`$ for a fixed $`t_0`$ reaches only $`\rho(S(2,1)[t_0]) \lt \rho(S(2,1))`$. In the construction with reserve pairs, the grade is carried by the number of reserve pairs, and the depth used is at most 2. The remaining question is which part of a typed program needs depth 3 or more.

**Replacing the instructions.** From Definition 7 (one step) of Chapter 5 of the guide and the table of Chapter 6, we replace each instruction by the following operation. Since values are referenced by the positions of their columns, the row of a value need not be decided by its rank.

| Instruction | Machine of Chapter 6 of the guide | Construction with reserve pairs |
|---|---|---|
| `alloc` | A branch opening one place, and placing | Make one value (Fact 20) |
| `fresh`, `pack` | The same | Make one marker, or one receipt that captures the marker and a value |
| `first`, `next` | A branch opening one place, and placing a receipt. The array is decided before the answer is known | Make one receipt. The answer is kept as a label |
| `allocBatch` | One branch opening $`n`$ places | One up move with index $`n`$ makes $`n`$ values |
| `call` | The path of Lemma 3, and the call expansion | The move (Fact 10) |
| `unpack` | An expansion with index 3 whose axis is the marker | Call the continuation with the value captured by the receipt as the argument |

- About `unpack`. By Definition 7 of Chapter 5 of the guide, $`\langle \mathtt{unpack}\ n\ m\ \mathit{tok}\ k, \varepsilon \rangle \to \langle B_\ast, [w'_1] \frown \vec w \rangle`$. Here $`w'_1`$ is the value captured by the receipt $`\varepsilon_{\mathit{tok}}`$, and $`B_\ast`$ and $`\vec w`$ are the body and the captured values of the continuation $`\varepsilon_k`$. This is the same as calling the continuation $`k`$ with the argument $`w'_1`$.
- About `allocBatch`. Repeating the operation that makes one value $`n`$ times uses $`n`$ reserve pairs. In rule (3), the grades of the values made together and the grade of the continuation may all be $`g \le d`$, so the grade needs to drop by 1 only. So, for the last column $`a`$, its record $`c`$, and the newest reserve pair $`(e, e+1)`$ before $`a`$, we cut the expansion $`A[n]`$ at the copy of $`e+1`$ in the copy $`B_n`$. Each of $`B_1, \ldots, B_{n-1}`$ is a copy of the whole $`[c, a)`$ and starts with a new record. The new values are the copies of $`e`$ in $`B_1, \ldots, B_n`$.
- In the table of Chapter 6 of the guide, the only operation whose expansion index grows with the number of places is the branch of `allocBatch`. The induction value makes, in its body at the element $`n`$, $`n`$ continuations with one `allocBatch` (proof of Theorem 1 of Chapter 5 of the guide). The moves and allocations of this construction use only expansions with index 1 or less. By König's lemma, the number of steps that can be made from one array by expansions with index 1 or less is bounded. On the other hand, after an answer of the oracle, a descending sequence of unbounded length can follow. Hence an operation whose index grows with the answers is needed. In this construction, the only operation whose index grows is the up move of `allocBatch`.

**Calling the same value again and again.** We checked the following fact with [`bottom_row_checks.py`](bottom_row_checks.py).

- **Fact 21 (calls from the value's own state).** From an array made in the same way as in Fact 19 ($`t = 2, 3`$, $`1 \le n \le 4`$), make a value $`h`$ by the method of Fact 20. Call $`h`$ by the move, and from the state after the call, call $`h`$ again. Repeat this.
  - Exactly $`3t+1`$ calls succeed. If one value is made between the calls, exactly $`3t`$ calls succeed ($`2 \le n \le 4`$). Neither depends on $`n`$.
  - The last call that succeeds is a row-1 up move whose axis is column 0. Right after this call, the last column enters, for the first time, another row-1 tree than $`h`$, and the next move does not reach $`h`$.
  - For example, for $`t = 2`$, $`n = 3`$, $`h`$ is column 13 and its record is column 8, and the axes of the 7 calls are columns 8, 13, 8, 8, 7, 0, 0 in order. Column 7 is the row-1 parent of column 8.

This is the pattern in which the body of a value calls the value itself. Typed programs cannot have this pattern. The body can use only the arguments and the captured values; the captured values were made before the value, and the arguments have smaller rank than the value.

**Running programs.**

- **Fact 22 (programs written by hand).** We implemented the construction with reserve pairs in [`bottom_row_checks.py`](bottom_row_checks.py) as a machine that runs programs in continuation-passing style.
  - Values are referenced by columns. When a value is made, the columns of the values it captures are recorded. When a move copies a segment, the values captured by the called value are referenced at the copies seen from the new last column.
  - An expansion does not change the columns before the last column, so parents and depths are computed only for the new columns. In some runs, every expansion was compared with the expansion as defined.
  - At every call, two things are checked: the number of reserve pairs before the new last column equals the grade of the called value (the number of reserve pairs before the value when it was made), and the captured values are row-0 ancestors of the new last column.

  Let $`h(y, k) = k(y)`$, and let $`T`$ be the value that receives a value $`g`$ and makes and returns $`g \circ g`$. On arrays made in the same way as in Fact 19 ($`t = 2`$), each of the following 23 programs ran to its end.
  - The $`N`$-fold composition of $`h`$ ($`N \le 4`$).
  - Using $`T`$ $`m`$ times to call $`h`$ $`2^m`$ times ($`m \le 4`$; for $`m = 4`$ there are 55 calls).
  - Applying $`T`$ to $`T`$ itself ($`F_0 = T`$, $`F_{j+1} = T(F_j)`$, $`J \le 2`$). This program has no simple type, but it halts.
  - A value made in the body of a value `mk` is returned to a continuation made before `mk` was called, and is called from the body of another value `use`. This is repeated $`2^m`$ times with $`T`$ ($`m \le 3`$).
  - A value made in the body of a value `P` is packed into a receipt (`pack`), and the body of the continuation opens the receipt (`unpack`) and calls the value in it. This is repeated $`2^m`$ times with $`T`$ ($`m \le 3`$).
  - The body of the induction value at the element $`n`$ ($`n = 1, 2, 3, 5, 8`$). One up move (index $`n`$) makes $`n`$ continuations. Each continuation has as many reserve pairs before it as the continuation of the batch (2).
- **Fact 23 (random programs).** We made programs in continuation-passing style at random and ran them on the same machine.
  - We ran 1000 simply typed programs (the ranks of the types of values are at most 4) with 21 reserve pairs ($`t = 2`$). 986 of them ran to their end (with at most 50 calls), and the other 14 stopped because the reserve pairs ran out. None stopped at a call.
  - We ran 300 untyped programs (every value takes 2 arguments, and any variable may be passed) for $`t = 2, 3`$ with 13 and 21 reserve pairs. Every program that stopped at a call stopped because the value was in another row-1 tree than the last column and the move did not reach it. The others ran out of reserve pairs or reached the length limit of the array.

  | Untyped programs (300) | $`t = 2`$ | $`t = 3`$ |
  |---|---|---|
  | Stopped with 13 reserve pairs because the move did not reach the value | 295 | 286 |
  | Number of calls before that (least, median) | 5, 8 | 8, 11 |
  | Same way of stopping and same number of calls with 13 and 21 reserve pairs | 295 | 284 |

**Programs for which stopping cannot be avoided.**

- The arrays of Fact 19 for $`t = 2`$ are obtained from $`S(2,1)[2]`$ by repeated expansions, so their ranks are smaller than $`\rho(S(2,1)[2])`$. If this construction runs, without stopping, the program $`c_D`$ made from a derivation $`D`$ of $`\mathrm{Min}(\varphi)`$ for a presentation $`\varphi`$, then the ranking of §6.5 of Chapter 6 of the guide shows that the order type of $`\varphi`$ is smaller than $`\rho(S(2,1)[2])`$.
- By $`\beta_3 \le p_4`$, $`\Pi^1_4\text{-}\mathsf{CA}_0`$ derives $`\mathrm{Min}(\varphi)`$ for a presentation $`\varphi`$ whose order type is at least $`\rho(S(2,1)[2])`$. On that program, this construction stops somewhere. If the conjecture $`p_2 = \rho(S(2,1))`$ is true, the same holds for derivations in $`\Pi^1_2\text{-}\mathsf{CA}_0`$.
- The programs of Facts 22 and 23 do not use the oracle, and their execution is a single finite sequence. That they do not stop does not contradict the argument above. To find where the construction stops, one needs programs made from derivations as above. Their executions are beyond the size this machine can handle.

**The role of the depth $`t`$.**

- Every array of Fact 19 is obtained from $`S(2,1)[t]`$, and $`\rho(S(2,1)) = \sup_t \rho(S(2,1)[t])`$. Every construction whose initial array is below $`S(2,1)[t_0]`$ for a fixed $`t_0`$ reaches only $`\rho(S(2,1)[t_0])`$. Hence, if the conjecture $`p_2 = \rho(S(2,1))`$ is true, a construction that runs the programs of $`\Pi^1_2\text{-}\mathsf{CA}_0`$ must take $`t`$ larger according to the program.
- In the construction with reserve pairs, the grade is carried by the number of reserve pairs (Facts 20, 22). The depth used is at most 2.
- In Facts 21 and 23, the number of calls before an untyped program stops hardly depends on the number of reserve pairs, and it grows with $`t`$. In particular, in Fact 21, $`t`$ decides the number of calls until the axis of the move to the same value goes down to column 0. This number is different from the grade.

**Remaining question.** Which part of a typed program needs depth 3 or more? In other words, in a construction whose initial array is below $`S(2,1)[t]`$ with $`t`$ taken larger according to the program, what does the added depth carry? One candidate is the rank of values. hzyhhzy's machine uses one row for each rank. $`\downarrow S(2,1)`$ has only 3 rows, but the depth inside the region of a record can be used up to $`t+1`$. We have not tried this candidate.

The same holds one level lower. In 2 rows, an array made in the same way as in Fact 19 is below $`S(1,1)[2]`$, and $`\rho(S(1,1)[2]) \lt \rho(S(1,1))`$. $`\rho(S(1,1))`$ is the Bachmann–Howard ordinal, the ordinal of $`\Pi^1_1\text{-}\mathsf{CA}_0^-`$ (§6.8). Hence in 2 rows, too, a construction with the depth fixed at 2 does not reach $`\Pi^1_1\text{-}\mathsf{CA}_0^-`$. We have not implemented the construction in 2 rows.

Notes:

- Facts 22 and 23 check the 3 operations only in states that small programs reach. They do not show that every typed program runs without stopping. By Conclusion 4, that does not hold.
- When opening a receipt, the machine does not check that the marker is the marker of the receipt. The types of Chapter 5 of the guide guarantee it.
- The count $`3t+1`$ of Fact 21 was checked only for $`t = 2, 3`$.

This question was examined in §6.11.

### 6.11 Typed programs that stop

We examined the remaining question of §6.10 by measuring how far the axes of the moves go down. We call the number of row-1 ancestors of a column $`x`$ the **height** of $`x`$. Column 0 has height 0. In Fact 21, after a row-1 up move whose axis is column 0 (height 0), the last column entered another row-1 tree than the value.

**Conclusion.**

1. Typed programs, too, can stop at $`t = 2`$. They stop in the same way as in Fact 21: after a row-1 up move whose axis is column 0, the value to be called is in another row-1 tree than the last column. This program runs to its end at $`t = 3`$ (Fact 24). Conclusion 2 of §6.10 holds only for the programs tried there.
2. However, this stop does not come from a lack of the initial depth $`t`$. If one token (a value of type b, which is never called) is made before the program, it runs to its end at $`t = 2`$. If $`k`$ tokens are made, the least height of the axes of the row-1 up moves becomes $`2k-1`$ (Fact 24). Height can be supplied by making values.
3. The heights that typed programs use are small in the range we tried. For random programs they are at most 2, and 2 occurred only in the setting where the upper bound of the ranks of the types of values is 8 (Fact 25). Increasing the length $`n`$ of an induction did not increase the height used (Fact 26).
4. Hence, in the range we tried, the height used by one run can likely be supplied by a few values made beforehand. For the program of Fact 24, one token made beforehand was enough instead of depth 3. To the question of §6.10, "which part of a typed program needs depth 3 or more", the answer for one run is that, in the range we tried, no part needing depth 3 was found.
5. On the other hand, by the argument of §6.7, this construction stops somewhere on the programs made from derivations of $`\Pi^1_4\text{-}\mathsf{CA}_0`$. Both the initial array and the tokens made beforehand are decided before the answers of the oracle. If the height used had a bound independent of the answers, and the construction did not stop once that many values were made beforehand, this would contradict the argument of §6.7. Hence one of the following happens: the height used grows with the answers; a condition other than height (the number of reserve pairs before, the positions of the captured values) fails; or the construction stops even with enough height. None of them happened in the forms we tried.

**A run that stops (Fact 24).** We checked the following fact with [`bottom_row_checks.py`](bottom_row_checks.py).

- **Fact 24 (a typed program that stops at $`t = 2`$).** We made random programs in the same way as in Fact 23, with the upper bound of the ranks of the types of values raised to 8 and the upper bound of the size raised to 300. Of 300 of them, 2 stopped at $`t = 2`$. We shrank one of them by replacing subterms with `halt` while keeping the property that it stops. Let $`P`$ be the resulting program. $`P`$ consists of 24 allocations and 16 calls, and the ranks of the types of its values are at most 8. The script checks that $`P`$ is simply typed with a type checker separate from the generator.
  - Run from the array of Fact 19 with $`t = 2`$ (31 or 41 reserve pairs), it stops at the 24th call. The value to be called is in another row-1 tree than the last column. Before that, a row-1 up move whose axis is column 0 occurs.
  - From $`t = 3`$ (31 reserve pairs), it runs to its end.
  - The program that makes $`k`$ tokens before $`P`$ runs to its end from $`t = 2`$. The least height of the axes of its row-1 up moves is $`2k-1`$ ($`k = 1, 2, 3`$).

In the run at $`t = 2`$, the record made by the first allocation is column 62 (height 2). This is the position of the initial last column. Its row-1 parent, column 61 (height 1), is the depth-1 column of the last reserve pair. Of the 24 calls up to the stop, 17 are row-1 up moves, and there are 6 consecutive pairs of them whose axes have heights 2 and 1. The 20th call is a row-2 up move whose axis is column 0, and the 21st is a row-1 up move whose axis is column 0. At $`t = 3`$, the axis of the 21st call is a column of height 1, and the tree does not split.

In $`P`$, the first value made in the main context lies right above the first record. When a value made later in the main context is called from the body of that value, the axis of the move goes down to the row-1 parent of that value. We think that the way $`P`$ stops comes from this. When tokens are made beforehand, the values of the main context are made correspondingly higher.

**Heights used (Facts 25, 26).** Taking as the initial array the array of Fact 19 with $`t = 6`$, we call $`6`$ minus the least height of the axes of the row-1 up moves the **height used** by the program.

- **Fact 25 (random programs).** We made 200 simply typed random programs for each upper bound 4 and 8 of the ranks of the types of values (with the upper bound 300 of the size). All of them ran to their end.

  | Upper bound of the ranks of the types of values | Height used at most 0, or no row-1 up move | 1 | 2 |
  |---|---|---|---|
  | 4 | 141 | 59 | 0 |
  | 8 | 142 | 54 | 4 |

- **Fact 26 (no accumulation over an induction).** Each of the following 3 families of typed programs runs to its end from $`t = 2`$. In each family, the least height of the axes of the row-1 up moves does not depend on $`n`$.
  - $`P`$ made the step of an induction (length $`n = 1, 2, 3`$). The least height is 4.
  - Induction values nested to depth $`d = 1, 2, 3`$ (outer length $`n = 3, 6`$, inner length 3). The least height is 6. For $`d = 3`$, $`n = 6`$ there are 157 calls.
  - The induction that repeats $`g \mapsto g \circ g`$ $`n`$ times ($`n = 1, \ldots, 4`$). The type of $`g`$ has rank 2, and the type of the repeated value has rank 3. The least height is 7.

In additional searches that are not in the script, we also saw the following.

- In several thousand random programs in total, with upper bounds 2 to 12 of the ranks of the types of values, the height used was at most 2. It was 2 only for programs in which some type of a value has rank 6 or more. The height used was not related to the depth of nesting of allocations or to the number of calls.
- We tried to increase the height used by hill climbing that remakes subterms, but it did not exceed 1 for the upper bounds 4 and 6 of the rank, and 2 for 8.
- Keeping the rank of the types at 2, we nested $`k`$ times the pattern in which an old value is called again from the body of a value that it called ($`k \le 24`$). No row-1 up move occurred.

**Two ways to make height.** By Fact 24, the height used by one run can be supplied either by the initial depth $`t`$ or by values made beforehand. On the array, the two differ as follows.

| | Increasing the initial depth $`t`$ | Making values beforehand |
|---|---|---|
| Columns added | Columns of depth $`3, \ldots, t`$ inside the region of a record | Records and values (records can be stacked without bound, as in Fact 12) |
| Initial array | Below $`S(2,1)[t]`$ | Still below $`S(2,1)[2]`$ |
| Whole execution tree of a derivation of $`\Pi^1_4\text{-}\mathsf{CA}_0`$ | With $`t`$ fixed, it stops by the argument of §6.10 | With the number fixed, it stops by the argument of §6.7 |

**Remaining questions.**

- Where does this construction stop on the programs made from derivations of $`\Pi^1_4\text{-}\mathsf{CA}_0`$? A candidate is a form in which the height used grows with the answers of the oracle. In the inductions we tried, the height used did not grow, even when the length $`n`$ is regarded as the answer.
- Where do the height supplied by values made beforehand and the height supplied by the initial depth $`t`$ differ? On the side of ordinals, values made beforehand keep the initial array below $`S(2,1)[2]`$, while increasing $`t`$ raises the initial array. Hence, in a form in which the height used grows with the answers, the two should work differently.

Notes:

- Facts 24 to 26 were checked with the same machine as Facts 22 and 23. This machine computes the meaning of values inside the script, and the array decides only whether the moves and allocations can be made.
- The explanation of how the stop of Fact 24 occurs (the positions of the values of the main context) was read off the record of one run, and is not shown in general.
- The inductions of Fact 26 have the length $`n`$ written in the program. None of the families uses the instructions that receive answers of the oracle (`first`, `next`).

## References

- M. Rathjen, Recent advances in ordinal analysis: $`\Pi^1_2`$-CA and related systems, *Bull. Symbolic Logic* 1 (1995) 468–485. [doi:10.2307/421132](https://doi.org/10.2307/421132)
- M. Rathjen, An ordinal analysis of parameter free $`\Pi^1_2`$-comprehension, *Arch. Math. Logic* 44 (2005) 263–362. [doi:10.1007/s00153-004-0232-4](https://doi.org/10.1007/s00153-004-0232-4)
- T. Arai, An ordinal analysis of a single stable ordinal. [arXiv:2208.12944](https://arxiv.org/abs/2208.12944)
- A. Freund, Impredicativity and trees with gap condition: a second course on ordinal analysis. [arXiv:2204.09321](https://arxiv.org/abs/2204.09321)
- J. P. Aguilera, F. Pakhomov, The $`\Pi^1_2`$ consequences of a theory. [arXiv:2109.11652](https://arxiv.org/abs/2109.11652)
- H. Jeon, The behavior of higher proof theory I: Case $`\Sigma^1_2`$. [arXiv:2406.03801](https://arxiv.org/abs/2406.03801)
- R. Hunter, Well-orderedness of the Bashicu matrix system. [arXiv:2307.04606](https://arxiv.org/abs/2307.04606)
- G. Wilken, A glimpse of $`\Sigma_3`$-elementarity, in *The Legacy of Kurt Schütte*, Springer (2020) 415–441. [doi:10.1007/978-3-030-49424-7_21](https://doi.org/10.1007/978-3-030-49424-7_21)
- S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Introduction I.13. [chapter 1 (PDF)](https://sgslogic.net/t20/sosoa/chapter1.pdf)
- Googology Wiki (Miraheze), [Bashicu matrix system](https://googology.miraheze.org/wiki/Bashicu_matrix_system)
- A. P. Goucher, [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)
- koteitan, [guide-of-z2-eq-bm4](https://github.com/koteitan/guide-of-z2-eq-bm4) (an explanation of the mathematics of Goucher's proof. The 1-row version is [misc/pa-leq-prss](https://github.com/koteitan/guide-of-z2-eq-bm4/tree/main/misc/pa-leq-prss))
- hzyhhzy, [proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) ([bms-bounds/PROOF.md](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/PROOF.md))
- MathOverflow, [question 518288](https://mathoverflow.net/q/518288)
- koteitan, [bms-elem-pattern](https://github.com/koteitan/bms-elem-pattern)
