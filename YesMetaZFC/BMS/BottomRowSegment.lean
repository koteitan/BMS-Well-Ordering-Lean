import YesMetaZFC.BMS.HeightDescent

/-!
# The segment below a diagonal array: a bounded bottom row

A BM4 expansion increases only the rows strictly above the maximal parent row
`m₀`, and `m₀` is smaller than the number of rows. Hence the bottom row of an
array is never increased: every bottom-row entry of `A[n]` already occurs in the
bottom row of `A`, and it occurs in a column other than the last one.

Write `S(H, k)` for the diagonal array with `H + 1` rows and columns
`(0,…,0)(1,…,1)…(k+1,…,k+1)`, so `S(2, 1) = (0,0,0)(1,1,1)(2,2,2)`. The main
theorem `below_iff_l` says that a generated array lies strictly below `S(H, k)`
exactly when it has at most `H + 1` rows and every entry of row `H` is at most
`k`.

* `H = 2`, `k = 1`: the arrays below `(0,0,0)(1,1,1)(2,2,2)` are the trio-sequence
  arrays whose bottom row only uses `0` and `1`
  (`(0,0,0)(1,1,1)(2,2,{1,0})…`).
* `H = 1`, `k = 1`: the arrays below `(0,0)(1,1)(2,2)` are the pair-sequence
  arrays whose bottom row only uses `0` and `1`.

The direction "below implies bounded" holds outright. The converse needs
comparability of generated arrays, so `below_iff_l` takes the strict well-order of
the generated arrays as a hypothesis. The bridge project proves that
hypothesis without conditions as `bm4_strictWellOrder_l`.
-/

namespace YesMetaZFC.BMS.BottomRowSegment

open StabilityFrame HeightDescent

set_option autoImplicit false

/-! ## The bottom row is never increased -/

/-- If `(l.take n)[i]? = some v`, then `l[i]? = some v`. -/
theorem take_entry_l {l : List Nat} {n i value : Nat}
    (h : (l.take n)[i]? = some value) : l[i]? = some value := by
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · simp at h

/-- A copy block leaves every row `row ≥ m₀` unchanged. -/
theorem copy_row_l {array block : BMSArray}
    {m₀ parentColumn copyNumber row value : Nat}
    {lastColumn column : List Nat} (hRow : m₀ ≤ row)
    (hMem : column ∈ copyBlock array block m₀ parentColumn copyNumber lastColumn)
    (hValue : column[row]? = some value) :
    ∃ source ∈ block, source[row]? = some value := by
  unfold copyBlock at hMem
  dsimp only at hMem
  rcases List.mem_mapIdx.mp hMem with ⟨index, hIndex, hColumn⟩
  refine ⟨block[index], List.getElem_mem hIndex, ?_⟩
  subst column
  have hNotLt : ¬ row < m₀ := by omega
  rw [List.getElem?_mapIdx] at hValue
  cases hSource : block[index][row]? with
  | none => simp [hSource] at hValue
  | some source =>
      simp [hSource, ascending, hNotLt] at hValue
      subst hValue
      rfl

/-- The maximal parent row is below the height of the last column. -/
theorem parent_row_lt_l {array : BMSArray} {height m₀ lastIndex : Nat}
    (hUniform : UniformHeight height array) (hLength : array.length = lastIndex + 1)
    (hMaximal : maximalParentRow array = some m₀) :
    m₀ < height := by
  simp only [maximalParentRow, hLength] at hMaximal
  have hLt := greatestBelow?_some_lt hMaximal
  have hLast : array[lastIndex]? = some array[lastIndex] :=
    List.getElem?_eq_getElem (by omega)
  have hLastLength : array[lastIndex].length = height :=
    hUniform _ (List.getElem_mem (by omega))
  simpa [hLast, hLastLength] using hLt

/--
Every entry of `expandRaw array index` in a row `row` with `height ≤ row + 1`
(the bottom row, or a row below it) already occurs in that row of `array`,
in a column other than the last one.
-/
theorem raw_row_l {array : BMSArray} {height index row value : Nat}
    {column : List Nat} (hUniform : UniformHeight height array)
    (hRow : height ≤ row + 1)
    (hMem : column ∈ expandRaw array index) (hValue : column[row]? = some value) :
    ∃ source ∈ array.take (array.length - 1), source[row]? = some value := by
  unfold expandRaw at hMem
  split at hMem
  next => simp at hMem
  next lastIndex hLength =>
    have hTake : array.length - 1 = lastIndex := by omega
    rw [hTake]
    dsimp only at hMem
    split at hMem
    next => exact ⟨column, hMem, hValue⟩
    next m₀ hMaximal =>
      split at hMem
      next => exact ⟨column, hMem, hValue⟩
      next parentColumn hParent =>
        have hParentLt : parentColumn < lastIndex := parent_some_lt hParent
        rcases List.mem_append.mp hMem with hGood | hCopies
        · refine ⟨column, ?_, hValue⟩
          have hEq : array.take parentColumn =
              (array.take lastIndex).take parentColumn := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hParentLt)]
          rw [hEq] at hGood
          exact List.mem_of_mem_take hGood
        · rcases List.mem_flatMap.mp hCopies with ⟨copyNumber, _, hBlock⟩
          have hm₀ : m₀ ≤ row := by
            have := parent_row_lt_l hUniform hLength hMaximal
            omega
          rcases copy_row_l hm₀ hBlock hValue with
            ⟨source, hSource, hSourceValue⟩
          refine ⟨source, ?_, hSourceValue⟩
          unfold slice at hSource
          rw [← List.drop_take] at hSource
          exact List.mem_of_mem_drop hSource

/-! ## Arrays with a bounded bottom row -/

/--
`bottom_l row bound array`: the array has at most `row + 1` rows, and every
entry in row `row` is at most `bound`.
-/
def bottom_l (row bound : Nat) (array : ValidArray) : Prop :=
  height_l array ≤ row + 1 ∧
    ∀ column ∈ array.raw, ∀ value, column[row]? = some value → value ≤ bound

/--
The bottom row of `array.expand index` uses only values from the bottom row of
`array`, and only from columns other than the last one.
-/
theorem expand_row_l {array : ValidArray} {index row value : Nat}
    {column : List Nat} (hRow : height_l array ≤ row + 1)
    (hMem : column ∈ (array.expand index).raw) (hValue : column[row]? = some value) :
    ∃ source ∈ array.raw.take (array.raw.length - 1), source[row]? = some value := by
  change column ∈ trimZeroRows (expandRaw array.raw index) at hMem
  unfold trimZeroRows at hMem
  rcases List.mem_map.mp hMem with ⟨source, hSource, rfl⟩
  exact raw_row_l (uniform_l array) hRow hSource (take_entry_l hValue)

/-- Expansion preserves `bottom_l`. -/
theorem expand_l {row bound : Nat} {array : ValidArray}
    (h : bottom_l row bound array) (index : Nat) :
    bottom_l row bound (array.expand index) := by
  refine ⟨Nat.le_trans (expand_le_l array index) h.1, ?_⟩
  intro column hMem value hValue
  rcases expand_row_l h.1 hMem hValue with ⟨source, hSource, hSourceValue⟩
  exact h.2 source (List.mem_of_mem_take hSource) value hSourceValue

/-- Finite expansion paths preserve `bottom_l`. -/
theorem path_l {row bound : Nat} {larger smaller : ValidArray}
    (path : ExpansionPath larger smaller) (h : bottom_l row bound larger) :
    bottom_l row bound smaller := by
  induction path with
  | refl => exact h
  | tail _ edge ih =>
      rcases edge with ⟨index, rfl⟩
      exact expand_l ih index

/-- Strict descent in the BMS order preserves `bottom_l`. -/
theorem descent_l {row bound : Nat}
    {smaller larger : GeneratedArray}
    (descent : GeneratedStrictDescent smaller larger)
    (h : bottom_l row bound larger.1) :
    bottom_l row bound smaller.1 := by
  induction descent with
  | single step =>
      rcases step.1 with ⟨index, hIndex⟩
      rw [hIndex]
      exact expand_l h index
  | tail _ step ih =>
      rcases step.1 with ⟨index, hIndex⟩
      apply ih
      rw [hIndex]
      exact expand_l h index

/-! ## The diagonal target `S(H, k)` -/

/--
`target_l H k` is the generated array with `H + 1` rows and columns
`(0,…,0)(1,…,1)…(k+1,…,k+1)`. It is the expansion `(validSeed (H + 2))[k + 1]`.
-/
def target_l (H k : Nat) : GeneratedArray :=
  ⟨SeedExpansion.diagonal_l (H + 1) (k + 1), by
    rw [← SeedExpansion.expand_l]
    exact .expand (.seed _) _⟩

theorem target_raw_l (H k : Nat) :
    (target_l H k).1.raw = trimZeroRows
      ((List.range (k + 2)).map (fun i => List.replicate (H + 1) i ++ [0])) :=
  SeedExpansion.raw_l (H + 1) (k + 1)

/-- `S(2, 1)` is the trio-sequence array `(0,0,0)(1,1,1)(2,2,2)`. -/
theorem trio_target_l : (target_l 2 1).1.raw = [[0, 0, 0], [1, 1, 1], [2, 2, 2]] := by
  rw [target_raw_l]
  decide

/-- `S(1, 1)` is the pair-sequence array `(0,0)(1,1)(2,2)`. -/
theorem pair_target_l : (target_l 1 1).1.raw = [[0, 0], [1, 1], [2, 2]] := by
  rw [target_raw_l]
  decide

theorem target_height_l (H k : Nat) :
    trimHeight ((List.range (k + 2)).map
      (fun i => List.replicate (H + 1) i ++ [0])) = H + 1 := by
  have h := diagonal_eq_l (H + 1) (n := k + 1) (Nat.succ_pos k)
  simpa only [height_l, SeedExpansion.raw_l, trimHeight_trimZeroRows] using h

/-- Column `i ≤ k + 1` of `S(H, k)` has the value `i` in row `H`. -/
theorem target_entry_l (H k : Nat) {i : Nat} (hi : i < k + 2) :
    ((target_l H k).1.raw[i]?).bind (fun column => column[H]?) = some i := by
  have hEntry := entry?_trimZeroRows_of_lt
    ((List.range (k + 2)).map (fun i => List.replicate (H + 1) i ++ [0])) i H
    (by rw [target_height_l]; omega)
  unfold entry? at hEntry
  rw [target_raw_l, hEntry]
  simp [List.getElem?_range hi, List.getElem?_append_left]

/-- `S(H, k)` itself is not bottom-bounded by `k`: its last column has `k + 1`. -/
theorem target_not_l (H k : Nat) :
    ¬ bottom_l H k (target_l H k).1 := by
  intro h
  have hEntry := target_entry_l H k (i := k + 1) (by omega)
  cases hColumn : (target_l H k).1.raw[k + 1]? with
  | none => simp [hColumn] at hEntry
  | some column =>
      simp only [hColumn, Option.bind_some] at hEntry
      have := h.2 column (List.mem_of_getElem? hColumn) (k + 1) hEntry
      omega

/-- Every expansion `S(H, k)[n]` is bottom-bounded by `k`. -/
theorem target_expand_l (H k index : Nat) :
    bottom_l H k ((target_l H k).1.expand index) := by
  have hHeight : height_l (target_l H k).1 ≤ H + 1 :=
    diagonal_le_l (H + 1) (k + 1)
  refine ⟨Nat.le_trans (expand_le_l _ index) hHeight, ?_⟩
  intro column hMem value hValue
  rcases expand_row_l hHeight hMem hValue with ⟨source, hSource, hSourceValue⟩
  rcases List.getElem_of_mem hSource with ⟨i, hi, hGet⟩
  have hLength : (target_l H k).1.raw.length = k + 2 := SeedExpansion.length_l (H + 1) (k + 1)
  have hi' : i < k + 1 := by
    simp only [List.length_take, hLength] at hi
    omega
  have hEntry := target_entry_l H k (i := i) (by omega)
  have hRaw : (target_l H k).1.raw[i]? = some source := by
    rw [← hGet, List.getElem_take]
    exact List.getElem?_eq_getElem _
  simp only [hRaw, Option.bind_some, hSourceValue, Option.some.injEq] at hEntry
  omega

/-! ## Main theorem -/

/-- Every generated array strictly below `S(H, k)` is bottom-bounded by `k`. -/
theorem below_l {H k : Nat} {array : GeneratedArray}
    (hBelow : GeneratedStrictDescent array (target_l H k)) :
    bottom_l H k array.1 := by
  generalize hTarget : target_l H k = top at hBelow
  induction hBelow with
  | single step =>
      subst hTarget
      rcases step.1 with ⟨index, hIndex⟩
      rw [hIndex]
      exact target_expand_l H k index
  | tail prior step _ =>
      subst hTarget
      rcases step.1 with ⟨index, hIndex⟩
      exact descent_l prior (by
        rw [hIndex]
        exact target_expand_l H k index)

/--
A bottom-bounded array never lies above or at `S(H, k)`. This direction needs no
comparability.
-/
theorem not_above_l {H k : Nat} {array : GeneratedArray}
    (h : bottom_l H k array.1) :
    array ≠ target_l H k ∧ ¬ GeneratedStrictDescent (target_l H k) array := by
  constructor
  · intro hEq
    exact target_not_l H k (hEq ▸ h)
  · intro hDescent
    exact target_not_l H k (descent_l hDescent h)

/--
**Characterisation of the segment below `S(H, k)`.** Given the strict well-order
of the generated arrays (proved without conditions in the bridge project as
`bm4_strictWellOrder_l`), a generated array lies strictly below `S(H, k)` exactly
when it has at most `H + 1` rows and every entry of row `H` is at most `k`.
-/
theorem below_iff_l {H k : Nat}
    (hOrder : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (array : GeneratedArray) :
    GeneratedStrictDescent array (target_l H k) ↔ bottom_l H k array.1 := by
  constructor
  · exact below_l
  · intro h
    rcases hOrder.trichotomy array (target_l H k) with hEq | hBelow | hAbove
    · exact absurd hEq (not_above_l h).1
    · exact hBelow
    · exact absurd hAbove (not_above_l h).2

/--
**Trio case.** The generated arrays below `(0,0,0)(1,1,1)(2,2,2)` are exactly
those with at most three rows whose bottom row (row `2`) only uses `0` and `1`.
-/
theorem trio_l
    (hOrder : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (array : GeneratedArray) :
    GeneratedStrictDescent array (target_l 2 1) ↔ bottom_l 2 1 array.1 :=
  below_iff_l hOrder array

/--
**Pair case.** The generated arrays below `(0,0)(1,1)(2,2)` are exactly those
with at most two rows whose bottom row (row `1`) only uses `0` and `1`.
-/
theorem pair_l
    (hOrder : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (array : GeneratedArray) :
    GeneratedStrictDescent array (target_l 1 1) ↔ bottom_l 1 1 array.1 :=
  below_iff_l hOrder array

end YesMetaZFC.BMS.BottomRowSegment
