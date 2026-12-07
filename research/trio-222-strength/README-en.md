[← Back](../../README.md) | [Chinese](README.md) | [English](README-en.md) | [Japanese](README-ja.md)

# The strength of (0,0,0)(1,1,1)(2,2,2)

This document studies the theory $`T`$ whose proof-theoretic ordinal is the order type of the initial segment $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$ of BMS (the arrays of the trio sequence that start with $`(0,0,0)(1,1,1)(2,2,\{1,0\})\cdots`$).

- **Existing results**: hzyhhzy has shown $`|\Pi^1_2\text{-}\mathsf{CA}_0| \le \text{trio sequence} \le |\Pi^1_4\text{-}\mathsf{CA}_0|`$ (the left inequality in Lean, the right one on paper). The equality $`|\Pi^1_2\text{-}\mathsf{CA}_0| = \text{trio sequence}`$ is stated to be open (§1)
- **Formalized result**: This segment equals the set of "generated arrays with at most 3 rows whose bottom-row values are only $`0, 1`$" (Lean, §2)
- **Conjecture**: $`T = \Pi^1_2\text{-}\mathsf{CA}_0`$. That is, $`\mathrm{ot}(\downarrow(0,0,0)(1,1,1)(2,2,2)) = |\Pi^1_2\text{-}\mathsf{CA}_0|`$. If this is true, $`|\Pi^1_2\text{-}\mathsf{CA}_0|`$ is strictly smaller than the whole trio sequence (§3)
- **Rejected candidate**: Arai's $`\Sigma^{1-}_2\text{-}\mathsf{CA} + \Pi^1_1\text{-}\mathsf{CA}_0`$ is considered too small (§4)
- **Relation to proof methods**: Why Hunter-style labelling and hzyhhzy's ranking, as they are, do not reach $`\downarrow(0,0,0)(1,1,1)(2,2,2)`$ (§1, §5)
- **Can Goucher's method decide it**: There is exactly one array $`X`$ with $`\rho(X) = \lvert \Pi^1_2\text{-}\mathsf{CA}_0 \rvert`$, and $`(0,0,0)(1,1,1) \prec X \preceq (0,0,0,0)(1,1,1,1)`$. Goucher's method alone cannot determine $`X`$. We state the two claims that are needed and the obstacle to them (in $`\downarrow(2,2,2)`$, every column has at most one ancestor in row 2) (§6.3). We state a proposal to move hzyhhzy's machine into $`\downarrow(2,2,2)`$, and the restriction that remains in this proposal (the only rank-3 value that can receive a new argument is the most recent one) (§6.4). The same restriction gives a contradiction one level lower (arrays with 2 rows and $`\Pi^1_1\text{-}\mathsf{CA}_0`$). The difference between the two levels is this. Among the values made under a new record, the ones that reach a call of an old record are only rank 0 at the lower level, and up to the arithmetic level (rank 1) at the $`\Pi^1_2`$ level (§6.5). There are two moves between the region of an old record and the new context (the down move carries values up to rank 1, and the up move carries values up to rank 2), and continuations do not need to be passed. The remaining restriction is that, in the region of an old record, the receipts of $`\Pi^1_1`$ and $`\Pi^1_2`$ sets of the new context cannot be opened (§6.6). In hzyhhzy's program, the situations that meet this restriction do not occur, so no reordering is needed. However, §6.6 and this conclusion rely only on the fact that the needed moves are possible now. This kind of argument works regardless of rank, and when applied to $`\Pi^1_4\text{-}\mathsf{CA}_0`$ it gives a wrong conclusion, so it does not decide the question. What decides it is that the needed moves remain possible afterwards (the room left in the array) (§6.7). We compare the forms of room. In $`\downarrow S(H,1)`$, any number of records can be stacked. What is restricted is the depth of the chain in the row one below, inside the region of a record (at most $`t+1`$, and it does not increase under expansion). This is the opposite form to hzyhhzy's machine. With 2 rows, the restriction on the top row corresponds to removing set parameters from the top-level comprehension ($`\Pi^1_1\text{-}\mathsf{CA}_0^-`$, the Bachmann–Howard ordinal). Taking the same form with 3 rows gives Arai's theory, which does not agree with the conjecture. The remaining question is whether the nesting depth of rank-2 values between records can be bounded by the derivation alone (§6.8)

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
