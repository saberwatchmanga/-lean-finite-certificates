import Mathlib

/-!
# The expected randomness of a random word has a limit

Source: https://mathoverflow.net/questions/373082
Credit: Sudharsan Rajendiran

MathOverflow 373082 defines, for a word `w` over a finite alphabet `A`: a nonempty word `u` is
`w`-fixed if `u` occurs exactly once as a (contiguous) subword of `w`; the dictionary `D(w)` is the
set of minimal `w`-fixed subwords of `w`; and the randomness of `w` is `ρ(w) = |D(w)| / |w|`.
(The question's examples: `D(mathoverflow)` has 10 elements, `D(stackexchange)` has the 8
elements `s, t, k, x, h, n, g, ac`; our definitions reproduce both.) Problem 1 asks for the expected
value `ρ_n(|A|)` of `ρ(w)` for a uniformly random word of length `n`, and for the value of
`lim_{n→∞} ρ_n(|A|)`, adding: I hope that this limit does exist. We state the existence of the
limit (the asker's stated expectation) for every nonempty finite alphabet; its value is not claimed.

Conventions: the alphabet is `Fin k` with `k ≥ 1`; words are lists; subwords are contiguous
factors, enumerated as the prefixes of the suffixes of `w`; the number of occurrences of `u` in `w`
counts the starting positions `i` with `(w.drop i).take |u| = u`; `u ∈ D(w)` means `u` is a
`w`-fixed subword of `w` and no other subword of `u` is `w`-fixed (minimality for the subword
order). `ρ_n` is the average of `ρ` over all `k^n` words of length `n`, and `ρ` of the empty word
is `0` (irrelevant for the limit).
-/

namespace OMA.S_mo_373082

open Filter Topology

/-- All contiguous subwords (factors) of `w`, with repetitions. -/
def factors {α : Type} (w : List α) : List (List α) :=
  w.tails.flatMap List.inits

/-- The number of occurrences of `u` as a contiguous subword of `w`. -/
def occ {α : Type} [DecidableEq α] (w u : List α) : ℕ :=
  ((List.range (w.length + 1)).filter (fun i => (w.drop i).take u.length = u)).length

/-- `u` is `w`-fixed: nonempty and occurring exactly once in `w`. -/
def IsFixed {α : Type} [DecidableEq α] (w u : List α) : Prop :=
  u ≠ [] ∧ occ w u = 1

instance {α : Type} [DecidableEq α] (w u : List α) : Decidable (IsFixed w u) := by
  unfold IsFixed; infer_instance

/-- The dictionary `D(w)`: the minimal `w`-fixed subwords of `w`. -/
def dict {α : Type} [DecidableEq α] (w : List α) : Finset (List α) :=
  (factors w).toFinset.filter
    (fun u => IsFixed w u ∧ ∀ v ∈ factors u, v ≠ u → ¬ IsFixed w v)

/-- The randomness `ρ(w) = |D(w)| / |w|`. -/
noncomputable def rho {α : Type} [DecidableEq α] (w : List α) : ℝ :=
  ((dict w).card : ℝ) / w.length

/-- `ρ_n(k)`: the expected randomness of a uniformly random word of length `n` over `Fin k`. -/
noncomputable def expRho (k n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin k, rho (List.ofFn w)) / (k : ℝ) ^ n

end OMA.S_mo_373082



namespace WordEqualityCounting

variable {I : Type*} {A : Type*} [Fintype I] [Fintype A]

/-- Resolve each constrained coordinate to a free coordinate by following earlier sources. -/
private def root (D : Finset I) [DecidableEq I] (rank : I → ℕ)
    (src : I → I) (earlier : ∀ i ∈ D, rank (src i) < rank i) (i : I) :
    {j // j ∉ D} :=
  if h : i ∈ D then root D rank src earlier (src i) else ⟨i,h⟩
termination_by rank i
decreasing_by exact earlier i h

open Classical in
/-- Each constrained coordinate removes one independent choice. -/
theorem card_constraints (D : Finset I) [DecidableEq I] (rank : I → ℕ)
    (src : I → I) (earlier : ∀ i ∈ D, rank (src i) < rank i) :
    Nat.card {w : I → A // ∀ i ∈ D, w i = w (src i)} =
      Fintype.card A ^ (Fintype.card I - D.card) := by
  classical
  let R := root D rank src earlier
  have hfree (i : I) (h : i ∉ D) : R i = ⟨i,h⟩ := by
    unfold R
    rw [root.eq_def]
    simp [h]
  have hdep (i : I) (h : i ∈ D) : R i = R (src i) := by
    unfold R
    rw [root.eq_def]
    simp [h]
  let e : {w : I → A // ∀ i ∈ D, w i = w (src i)} ≃ ({j // j ∉ D} → A) :=
    { toFun := fun w i => w.1 i.1
      invFun := fun w => ⟨fun i => w (R i), fun i hi => congrArg w (hdep i hi)⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext i
        change w.1 (R i).1 = w.1 i
        induction ht : rank i using Nat.strong_induction_on generalizing i with
        | h r ih =>
          by_cases hi : i ∈ D
          · rw [hdep i hi, ih (rank (src i)) (ht ▸ earlier i hi) (src i) rfl, w.2 i hi]
          · rw [hfree i hi]
      right_inv := by
        intro w
        funext i
        change w (R i.1) = w i
        rw [hfree i.1 i.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl]
  congr
  simp

end WordEqualityCounting

namespace WordEqualityCounting

variable {n : ℕ} {A : Type*}

private def coord (q : ℕ) {L : ℕ} (hq : q+L ≤ n) : Fin L ↪ Fin n where
  toFun j := ⟨q+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    change q+i.val = q+j.val at this
    omega

def block (q : ℕ) {L : ℕ} (hq : q+L ≤ n) : Finset (Fin n) :=
  Finset.univ.map (coord q hq)

@[simp] theorem card_block (q : ℕ) {L : ℕ} (hq : q+L ≤ n) :
    (block q hq).card = L := by simp [block]

theorem mem_block {q L : ℕ} {hq : q+L ≤ n} {x : Fin n} :
    x ∈ block q hq ↔ q ≤ x.val ∧ x.val < q+L := by
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp h
    change q ≤ q+j.val ∧ q+j.val < q+L
    have := j.isLt
    omega
  · intro h
    refine Finset.mem_map.mpr ⟨⟨x.val - q, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change q+(x.val-q)=x.val
    omega

private def sourceAt (q r : ℕ) (j : Fin n) : Fin n :=
  if h : q+(j.val-r) < n then ⟨q+(j.val-r), h⟩ else j

private theorem sourceAt_val {q r L : ℕ} (hq : q+L ≤ n) (hr : r+L ≤ n)
    {j : Fin n} (hj : j ∈ block r hr) : (sourceAt q r j).val = q+(j.val-r) := by
  have h := mem_block.mp hj
  have hx : q+(j.val-r) < n := by omega
  simp [sourceAt, hx]

def Matches (w : Fin n → A) (q r L : ℕ) (hq : q+L ≤ n) (hr : r+L ≤ n) : Prop :=
  ∀ j : Fin L, w (coord q hq j) = w (coord r hr j)

private theorem matches_iff {q r L : ℕ} (hq : q+L ≤ n) (hr : r+L ≤ n)
    (w : Fin n → A) :
    Matches w q r L hq hr ↔ ∀ j ∈ block r hr, w j = w (sourceAt q r j) := by
  have he (j : Fin L) :
      sourceAt q r (coord r hr j) = coord q hq j := by
    apply Fin.ext
    have hm : coord r hr j ∈ block r hr := Finset.mem_map.mpr ⟨j, by simp, rfl⟩
    rw [sourceAt_val hq hr hm]
    change q+(r+j.val-r) = q+j.val
    omega
  constructor
  · intro h j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hj
    rw [he]
    exact (h i).symm
  · intro h i
    have hh := h (coord r hr i) (Finset.mem_map.mpr ⟨i, by simp, rfl⟩)
    rw [he] at hh
    exact hh.symm

theorem match_symm {q r L : ℕ} {hq : q+L ≤ n} {hr : r+L ≤ n} {w : Fin n → A} :
    Matches w q r L hq hr ↔ Matches w r q L hr hq :=
  ⟨fun h j => (h j).symm, fun h j => (h j).symm⟩

variable [Fintype A]

open Classical in
theorem card_match {q r L : ℕ} (hq : q+L ≤ n) (hr : r+L ≤ n) (hne : q ≠ r) :
    Nat.card {w : Fin n → A // Matches w q r L hq hr} =
      Fintype.card A ^ (n-L) := by
  have aux {i j : ℕ} (hi : i+L ≤ n) (hj : j+L ≤ n) (hlt : i < j) :
      Nat.card {w : Fin n → A // Matches w i j L hi hj} =
        Fintype.card A ^ (n-L) := by
    have he (k : Fin n) (hk : k ∈ block j hj) :
        (sourceAt i j k).val < k.val := by
      have h := mem_block.mp hk
      rw [sourceAt_val hi hj hk]
      omega
    calc
      _ = Nat.card {w : Fin n → A // ∀ k ∈ block j hj, w k = w (sourceAt i j k)} :=
        Nat.card_congr (Equiv.subtypeEquivRight (matches_iff hi hj))
      _ = _ := by
        rw [card_constraints (A := A) (block j hj) Fin.val (sourceAt i j) he, Fintype.card_fin, card_block]
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux hq hr h
  · exact (Nat.card_congr (Equiv.subtypeEquivRight (fun w : Fin n → A => match_symm (w := w) (hq := hq) (hr := hr)))).trans (aux hr hq h)

private theorem sourceAt_mem {q r L : ℕ} (hq : q+L ≤ n) (hr : r+L ≤ n)
    {j : Fin n} (hj : j ∈ block r hr) : sourceAt q r j ∈ block q hq := by
  have h := mem_block.mp hj
  rw [mem_block, sourceAt_val hq hr hj]
  omega

open Classical in
/-- Two copies wholly outside the reference blocks have two full sets of constraints
unless their endpoints are aligned with the reference blocks. -/
theorem card_two_external_matches {q q' r s L : ℕ}
    (hq : q+L ≤ n) (hq' : q'+L ≤ n) (hr : r+L ≤ n) (hs : s+L ≤ n)
    (hd : Disjoint (block q hq ∪ block q' hq') (block r hr ∪ block s hs))
    (hnalign : q+s ≠ q'+r) :
    Nat.card {w : Fin n → A // Matches w q r L hq hr ∧ Matches w q' s L hq' hs} =
      Fintype.card A ^ (n-2*L) := by
  let Q := block q hq ∪ block q' hq'
  let X := block r hr
  let Y := block s hs
  let both := X ∩ Y
  let f := sourceAt (n := n) q r
  let g := sourceAt (n := n) q' s
  let hi := fun j => max (f j) (g j)
  let lo := fun j => min (f j) (g j)
  let U := both.image hi
  have hf (j) (hj : j ∈ X) : f j ∈ Q := Finset.mem_union_left _ (sourceAt_mem hq hr hj)
  have hg (j) (hj : j ∈ Y) : g j ∈ Q := Finset.mem_union_right _ (sourceAt_mem hq' hs hj)
  have hlt (j) (hj : j ∈ both) : lo j < hi j := by
    have hx : j ∈ X := (Finset.mem_inter.mp hj).1
    have hy : j ∈ Y := (Finset.mem_inter.mp hj).2
    have h1 := mem_block.mp hx
    have h2 := mem_block.mp hy
    apply min_lt_max.mpr
    intro he
    have hh := congrArg Fin.val he
    change (sourceAt q r j).val = (sourceAt q' s j).val at hh
    rw [sourceAt_val hq hr hx, sourceAt_val hq' hs hy] at hh
    omega
  have hhi (j) (hj : j ∈ both) : hi j ∈ Q := by
    rcases le_total (f j) (g j) with h | h
    · change max (f j) (g j) ∈ Q
      rw [max_eq_right h]
      exact hg j (Finset.mem_inter.mp hj).2
    · change max (f j) (g j) ∈ Q
      rw [max_eq_left h]
      exact hf j (Finset.mem_inter.mp hj).1
  have hlo (j) (hj : j ∈ both) : lo j ∈ Q := by
    rcases le_total (f j) (g j) with h | h
    · change min (f j) (g j) ∈ Q
      rw [min_eq_left h]
      exact hf j (Finset.mem_inter.mp hj).1
    · change min (f j) (g j) ∈ Q
      rw [min_eq_right h]
      exact hg j (Finset.mem_inter.mp hj).2
  have hi_inj : Set.InjOn hi (both : Set (Fin n)) := by
    intro j hj k hk he
    change j ∈ both at hj
    change k ∈ both at hk
    obtain ⟨jx,jy⟩ := Finset.mem_inter.mp hj
    obtain ⟨kx,ky⟩ := Finset.mem_inter.mp hk
    have hjx := mem_block.mp jx
    have hjy := mem_block.mp jy
    have hkx := mem_block.mp kx
    have hky := mem_block.mp ky
    have hfv (a) (ha : a∈X) : (f a).val = q+(a.val-r) := sourceAt_val hq hr ha
    have hgv (a) (ha : a∈Y) : (g a).val = q'+(a.val-s) := sourceAt_val hq' hs ha
    have eqv := congrArg Fin.val he
    dsimp [hi] at eqv
    apply Fin.ext
    by_cases hh : q+s ≤ q'+r
    · have le_j : f j ≤ g j := by change (f j).val ≤ (g j).val; rw [hfv j jx, hgv j jy]; omega
      have le_k : f k ≤ g k := by change (f k).val ≤ (g k).val; rw [hfv k kx, hgv k ky]; omega
      rw [max_eq_right (show (f j).val ≤ (g j).val from le_j),
        max_eq_right (show (f k).val ≤ (g k).val from le_k), hgv j jy, hgv k ky] at eqv
      omega
    · have le_j : g j ≤ f j := by change (g j).val ≤ (f j).val; rw [hfv j jx, hgv j jy]; omega
      have le_k : g k ≤ f k := by change (g k).val ≤ (f k).val; rw [hfv k kx, hgv k ky]; omega
      rw [max_eq_left (show (g j).val ≤ (f j).val from le_j),
        max_eq_left (show (g k).val ≤ (f k).val from le_k), hfv j jx, hfv k kx] at eqv
      omega
  have hU : U ⊆ Q := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact hhi k hk
  have hdis : Disjoint U (X ∪ Y) := hd.mono_left hU
  let D := (X ∪ Y) ∪ U
  let rank := fun j : Fin n => if j ∈ Q then j.val else n+j.val
  let anchor := fun (i : Fin n) (h : i ∈ U) => (Finset.mem_image.mp h).choose
  have ha (i) (h : i ∈ U) : anchor i h ∈ both ∧ hi (anchor i h) = i :=
    (Finset.mem_image.mp h).choose_spec
  let src := fun j : Fin n =>
    if h : j ∈ U then lo (anchor j h)
    else if j∈X then f j else g j
  have hsrcU (j) (hj : j ∈ U) : src j = lo (anchor j hj) := by simp [src, hj]
  have hsrcX (j) (hj : j ∈ X) : src j = f j := by
    have hz : j ∉ U := fun hh => (Finset.disjoint_left.mp hdis) hh (Finset.mem_union_left _ hj)
    simp [src, hz, hj]
  have hsrcY (j) (hj : j ∈ Y) (hn : j ∉ X) : src j = g j := by
    have hz : j ∉ U := fun hh => (Finset.disjoint_left.mp hdis) hh (Finset.mem_union_right _ hj)
    simp [src, hz, hn]
  have earlier (j) (hj : j ∈ D) : rank (src j) < rank j := by
    rcases Finset.mem_union.mp hj with he | hu
    · have hn : j ∉ Q := fun h => (Finset.disjoint_left.mp hd) h he
      have hm : src j ∈ Q := by
        by_cases hx : j ∈ X
        · rw [hsrcX j hx]; exact hf j hx
        · have hy : j ∈ Y := (Finset.mem_union.mp he).resolve_left hx
          rw [hsrcY j hy hx]; exact hg j hy
      have h := (src j).isLt
      dsimp [rank]
      rw [if_pos hm, if_neg hn]
      omega
    · have hm := ha j hu
      have h1 := hlo _ hm.1
      have h2 := hU hu
      rw [hsrcU j hu]
      dsimp [rank]
      rw [if_pos h1, if_pos h2]
      exact (hlt _ hm.1).trans_le (le_of_eq hm.2)
  have equ (w : Fin n → A) : Matches w q r L hq hr ∧ Matches w q' s L hq' hs ↔
      ∀ j ∈ D, w j = w (src j) := by
    rw [matches_iff hq hr, matches_iff hq' hs]
    constructor
    · rintro ⟨h₁,h₂⟩ j hj
      rcases Finset.mem_union.mp hj with he | hu
      · by_cases hx : j ∈ X
        · rw [hsrcX j hx]; exact h₁ j hx
        · have hy : j ∈ Y := (Finset.mem_union.mp he).resolve_left hx
          rw [hsrcY j hy hx]; exact h₂ j hy
      · rw [hsrcU j hu]
        obtain ⟨hm, hh⟩ := ha j hu
        obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hm
        have hfold := (h₁ _ hx).symm.trans (h₂ _ hy)
        apply (congrArg w hh.symm).trans
        rcases le_total (f (anchor j hu)) (g (anchor j hu)) with h | h
        · simpa [hi, lo, max_eq_right h, min_eq_left h] using hfold.symm
        · simpa [hi, lo, max_eq_left h, min_eq_right h] using hfold
    · intro h
      constructor
      · intro j hj
        have hh := h j (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
        rw [hsrcX j hj] at hh
        exact hh
      · intro j hj
        have hh := h j (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
        by_cases hx : j ∈ X
        · rw [hsrcX j hx] at hh
          have hboth : j ∈ both := Finset.mem_inter.mpr ⟨hx,hj⟩
          have hmem : hi j ∈ U := Finset.mem_image.mpr ⟨j,hboth,rfl⟩
          have hh' := h (hi j) (Finset.mem_union_right _ hmem)
          rw [hsrcU _ hmem] at hh'
          have he : anchor (hi j) hmem = j :=
            hi_inj (ha _ hmem).1 hboth (ha _ hmem).2
          rw [he] at hh'
          have hoff : w (f j) = w (g j) := by
            rcases le_total (f j) (g j) with hle | hle
            · simpa [hi, lo, max_eq_right hle, min_eq_left hle] using hh'.symm
            · simpa [hi, lo, max_eq_left hle, min_eq_right hle] using hh'
          exact hh.trans hoff
        · rw [hsrcY j hj hx] at hh
          exact hh
  have hc : D.card = 2*L := by
    have hsum := Finset.card_union_add_card_inter X Y
    have hX : X.card = L := card_block r hr
    have hY : Y.card = L := card_block s hs
    have hUC : U.card = both.card := Finset.card_image_of_injOn hi_inj
    rw [Finset.card_union_of_disjoint hdis.symm, hUC]
    dsimp [both]
    omega
  calc
    _ = Nat.card {w : Fin n → A // ∀ j ∈ D, w j = w (src j)} :=
      Nat.card_congr (Equiv.subtypeEquivRight equ)
    _ = _ := by rw [card_constraints (A := A) D rank src earlier, Fintype.card_fin, hc]

end WordEqualityCounting


namespace WordDictionary

open OMA.S_mo_373082

variable {A : Type} [DecidableEq A]

def window (w : List A) (i m : ℕ) : List A := (w.drop i).take m

theorem length_window {w : List A} {i m : ℕ} (h : i+m ≤ w.length) :
    (window w i m).length = m := by
  unfold window
  simp [Nat.min_eq_left (show m ≤ w.length-i by omega)]

theorem window_window (w : List A) (i m j l : ℕ) (h : j+l ≤ m) :
    window (window w i m) j l = window w (i+j) l := by
  unfold window
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (show l ≤ m-j by omega)]

theorem mem_factors {w u : List A} :
    u ∈ factors w ↔ ∃ i, i+u.length ≤ w.length ∧ window w i u.length = u := by
  rw [factors, List.mem_flatMap]
  constructor
  · rintro ⟨t,ht,hu⟩
    obtain ⟨pre,h₁⟩ := (List.mem_tails t w).mp ht
    obtain ⟨post,h₂⟩ := (List.mem_inits u t).mp hu
    subst t
    subst w
    refine ⟨pre.length, by simp, ?_⟩
    simp [window]
  · rintro ⟨i,hi,he⟩
    refine ⟨w.drop i, (List.mem_tails _ _).2 (List.drop_suffix _ _), ?_⟩
    apply (List.mem_inits _ _).2
    rw [← he]
    apply List.take_prefix

private def positions (w u : List A) : Finset ℕ :=
  (Finset.range (w.length+1)).filter fun i => window w i u.length = u

private theorem mem_positions {u w : List A} (hu : u ≠ []) {i : ℕ} :
    i ∈ positions w u ↔ i+u.length ≤ w.length ∧ window w i u.length = u := by
  simp only [positions, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h,he⟩
    have hh := congrArg List.length he
    simp only [window, List.length_take, List.length_drop] at hh
    have hu0 := List.length_pos_iff_ne_nil.mpr hu
    have hmin : u.length ≤ w.length-i := hh ▸ Nat.min_le_right _ _
    have hstart : i ≤ w.length := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le] at hmin
      omega
    exact ⟨by omega,he⟩
  · rintro ⟨h,he⟩
    exact ⟨by omega,he⟩

private theorem card_positions (w u : List A) : (positions w u).card = occ w u := by
  unfold positions occ window
  rw [← List.toFinset_range]
  have eq : ((List.range (w.length + 1)).toFinset.filter
      (fun i => (w.drop i).take u.length = u)) =
    (((List.range (w.length + 1)).filter fun i => (w.drop i).take u.length = u).toFinset) := by
    ext
    simp
  rw [eq, List.toFinset_card_of_nodup]
  exact List.nodup_range.filter _

theorem isFixed_iff {w u : List A} : IsFixed w u ↔ u ≠ [] ∧
    ∃ i, i+u.length ≤ w.length ∧ window w i u.length = u ∧
      ∀ j, j+u.length ≤ w.length → window w j u.length = u → j = i := by
  constructor
  · rintro ⟨hu,ho⟩
    have hc : (positions w u).card = 1 := (card_positions w u).trans ho
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    have hi' : i ∈ positions w u := by simp [hi]
    obtain ⟨hb,hw⟩ := (mem_positions hu).mp hi'
    refine ⟨hu,i,hb,hw,?_⟩
    intro j hj hjw
    have hmem := (mem_positions hu).mpr ⟨hj,hjw⟩
    simpa [hi] using hmem
  · rintro ⟨hu,i,hi,he,huni⟩
    refine ⟨hu, ?_⟩
    rw [← card_positions w u]
    apply Finset.card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_singleton, mem_positions hu]
    exact ⟨fun h => huni j h.1 h.2, fun h => h.symm ▸ ⟨hi,he⟩⟩

theorem duplicate_not_fixed {w : List A} {i j m : ℕ}
    (hi : i+m ≤ w.length) (hj : j+m ≤ w.length) (hne : i ≠ j)
    (he : window w i m = window w j m) :
    ¬ IsFixed w (window w i m) := by
  intro h
  obtain ⟨_,a,_,_,huni⟩ := isFixed_iff.mp h
  rw [length_window hi] at huni
  exact hne ((huni i hi rfl).trans (huni j hj he.symm).symm)

theorem window_in_dict {w : List A} {i m : ℕ}
    (hm : 2 ≤ m) (hi : i+m ≤ w.length) (hu : IsFixed w (window w i m))
    (hp : ∃ j, j+(m-1) ≤ w.length ∧ j ≠ i ∧ window w i (m-1) = window w j (m-1))
    (hs : ∃ j, j+(m-1) ≤ w.length ∧ j ≠ i+1 ∧ window w (i+1) (m-1) = window w j (m-1)) :
    window w i m ∈ dict w := by
  classical
  let u := window w i m
  have hlen : u.length = m := length_window hi
  unfold dict
  rw [Finset.mem_filter, List.mem_toFinset]
  change u ∈ factors w ∧ IsFixed w u ∧ _
  refine ⟨mem_factors.mpr ⟨i, by rwa [hlen], by rw [hlen]⟩,hu,?_⟩
  intro v hv hne
  obtain ⟨a,ha,he⟩ := mem_factors.mp hv
  have ha' : a+v.length ≤ m := by
    change a+v.length ≤ u.length at ha
    rwa [hlen] at ha
  have hvlt : v.length < m := by
    by_contra! h
    have h₁ : a = 0 := by omega
    have h₂ : v.length = m := by omega
    rw [h₁, h₂] at he
    have he' : window u 0 m = u := by simp [window, ← hlen]
    exact hne (he.symm.trans he')
  have hv₂ : window w (i+a) v.length = v := by
    change window (window w i m) a v.length = v at he
    rwa [window_window _ _ _ _ _ ha'] at he
  by_cases ha0 : a = 0
  · obtain ⟨j,hj,hji,hjmatch⟩ := hp
    have hmm : v.length ≤ m-1 := by omega
    have hwEq : window w i v.length = window w j v.length := by
      have h := congrArg (fun l => window l 0 v.length) hjmatch
      rw [window_window _ _ _ _ _ (by omega), window_window _ _ _ _ _ (by omega)] at h
      simpa using h
    have hh := duplicate_not_fixed (show i+v.length ≤ w.length by omega)
      (show j+v.length ≤ w.length by omega) hji.symm hwEq
    simp [ha0] at hv₂
    rwa [hv₂] at hh
  · obtain ⟨j,hj,hji,hjmatch⟩ := hs
    have hf := congrArg (fun l => window l (a-1) v.length) hjmatch
    rw [window_window _ _ _ _ _ (by omega), window_window _ _ _ _ _ (by omega),
      show i+1+(a-1)=i+a by omega] at hf
    have hh := duplicate_not_fixed (show i+a+v.length ≤ w.length by omega)
      (show j+(a-1)+v.length ≤ w.length by omega) (show i+a ≠ j+(a-1) by omega) hf
    rwa [hv₂] at hh

def Starts (w : List A) (i : ℕ) : Prop :=
  ∃ m, 0 < m ∧ i+m ≤ w.length ∧ window w i m ∈ dict w

theorem absent_start {w : List A} {i m : ℕ}
    (hi : i+1+m ≤ w.length)
    (hp : ∃ j, j+m ≤ w.length ∧ j ≠ i ∧ window w i m = window w j m)
    (hu : IsFixed w (window w (i+1) m)) :
    ¬ Starts w i := by
  rintro ⟨l,hl,hil,hd⟩
  have hd' := (Finset.mem_filter.mp hd).2
  by_cases hle : l ≤ m
  · obtain ⟨j,hj,hne,hm⟩ := hp
    have h := congrArg (fun x => window x 0 l) hm
    rw [window_window _ _ _ _ _ (by omega), window_window _ _ _ _ _ (by omega)] at h
    exact duplicate_not_fixed hil (by omega) hne.symm (by simpa using h) hd'.1
  · have hic : window w (i+1) m ∈ factors (window w i l) := by
      apply mem_factors.mpr
      have hlen := length_window hil
      have hlen' := length_window (w := w) hi
      refine ⟨1, by rw [hlen,hlen']; omega, ?_⟩
      rw [hlen', window_window _ _ _ _ _ (by omega)]
    have hneq : window w (i+1) m ≠ window w i l := by
      intro h
      have h' := congrArg List.length h
      rw [length_window hi, length_window hil] at h'
      omega
    exact hd'.2 _ hic hneq hu

private theorem start_unique {w : List A} {i m l : ℕ}
    (hm : i+m ≤ w.length) (hl : i+l ≤ w.length)
    (hd : window w i m ∈ dict w) (hd' : window w i l ∈ dict w) : m = l := by
  have hno {a b : ℕ} (ha : i+a ≤ w.length) (hb : i+b ≤ w.length)
      (hda : window w i a ∈ dict w) (hdb : window w i b ∈ dict w) : ¬ a < b := by
    intro h
    have hsub : window w i a ∈ factors (window w i b) := by
      apply mem_factors.mpr
      refine ⟨0, by rw [length_window ha,length_window hb]; omega, ?_⟩
      rw [length_window ha, window_window _ _ _ _ _ (by omega), Nat.add_zero]
    have hne : window w i a ≠ window w i b := by
      intro he
      have q := congrArg List.length he
      rw [length_window ha,length_window hb] at q
      omega
    exact (Finset.mem_filter.mp hdb).2.2 _ hsub hne (Finset.mem_filter.mp hda).2.1
  exact le_antisymm (le_of_not_gt (hno hl hm hd' hd)) (le_of_not_gt (hno hm hl hd hd'))

open Classical in
theorem dict_card_starts (w : List A) :
    (dict w).card = ((Finset.range w.length).filter (Starts w)).card := by
  let hocc (u : List A) (hu : u ∈ dict w) := (isFixed_iff.mp (Finset.mem_filter.mp hu).2.1).2
  let f := fun u : List A => if hu : u ∈ dict w then (hocc u hu).choose else 0
  have hspec (u : List A) (hu : u ∈ dict w) :
      f u+u.length ≤ w.length ∧ window w (f u) u.length = u := by
    simpa only [f,dif_pos hu] using And.intro
      ((hocc u hu).choose_spec.1) ((hocc u hu).choose_spec.2.1)
  have himg : (dict w).image f = (Finset.range w.length).filter (Starts w) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hp := hspec u hu
      have hn := List.length_pos_iff_ne_nil.mpr ((isFixed_iff.mp (Finset.mem_filter.mp hu).2.1).1)
      exact ⟨by omega,u.length,hn,hp.1,by simpa [hp.2] using hu⟩
    · rintro ⟨_,m,hm,hi,hd⟩
      let u := window w i m
      have hu : u ∈ dict w := hd
      have huni := (hocc u hu).choose_spec.2.2
      have he : (hocc u hu).choose = i := by
        apply Eq.symm
        apply huni i
        · simpa [u,length_window hi] using hi
        · simp [u,length_window hi]
      exact ⟨u,hu,by simp [f,hu,he]⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro u hu v hv hf
  change u ∈ dict w at hu
  change v ∈ dict w at hv
  have hu' := hspec u hu
  have hv' := hspec v hv
  rw [← hf] at hv'
  have hlen := start_unique hu'.1 hv'.1 (by rw [hu'.2]; exact hu)
    (by rw [hv'.2]; exact hv)
  calc
    u = window w (f u) u.length := hu'.2.symm
    _ = v := by rw [hlen,hv'.2]

end WordDictionary


namespace UniformFinite

open Finset
variable {Ω : Type*} [Fintype Ω]

noncomputable def E (f : Ω → ℝ) : ℝ := (∑ x, f x) / (Fintype.card Ω : ℝ)

open Classical in
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

noncomputable def P (p : Ω → Prop) : ℝ := E (fun x => ind (p x))

theorem card_pos [Nonempty Ω] : 0 < (Fintype.card Ω : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Ω)

theorem e_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

@[simp] theorem e_const [Nonempty Ω] (r : ℝ) : E (fun _ : Ω => r) = r := by
  unfold E
  simp [Fintype.card_ne_zero, mul_comm]

theorem e_add (f g : Ω → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp [E, sum_add_distrib, add_div]

theorem e_sub (f g : Ω → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp [E, sum_sub_distrib, sub_div]

theorem e_mul (r : ℝ) (f : Ω → ℝ) : E (fun x => r * f x) = r * E f := by
  simp [E, ← mul_sum, mul_div_assoc]

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  unfold E
  rw [sum_comm, sum_div]

theorem p_compl [Nonempty Ω] (p : Ω → Prop) : P (fun x => ¬ p x) = 1 - P p := by
  classical
  unfold P
  have he : (fun x => ind (¬ p x)) = fun x => (1 : ℝ) - ind (p x) := by
    funext x
    by_cases h : p x <;> simp [ind,h]
  rw [he,e_sub,e_const]

theorem p_mono {p q : Ω → Prop} (h : ∀ x, p x → q x) : P p ≤ P q := by
  classical
  apply e_mono
  intro x
  by_cases hp : p x
  · simp [ind,hp,h x hp]
  · simp [ind,hp]; split <;> norm_num

open Classical in
theorem p_card (p : Ω → Prop) :
    P p = (Nat.card {x // p x} : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold P E ind
  rw [← Finset.sum_filter]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem p_union_bound {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) :
    P (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, P (p i) := by
  classical
  unfold P
  rw [← e_sum]
  apply e_mono
  intro x
  by_cases h : ∃ i ∈ s, p i x
  · obtain ⟨i,hi,hp⟩ := h
    rw [show ind (∃ j ∈ s, p j x) = 1 by simp [ind,show ∃ j ∈ s, p j x from ⟨i,hi,hp⟩]]
    exact (show (1 : ℝ) = ind (p i x) by simp [ind,hp]) ▸
      (single_le_sum (f := fun j => ind (p j x))
        (fun j _ => by unfold ind; split <;> positivity) hi)
  · rw [show ind (∃ j ∈ s, p j x) = 0 by simp [ind,h]]
    exact sum_nonneg (fun j _ => by unfold ind; split <;> positivity)

private noncomputable def count {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) (x : Ω) : ℝ :=
  ∑ i ∈ s, ind (p i x)

private theorem count_nat {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) (x : Ω) :
    ∃ m : ℕ, count s p x = m ∧ (0 < m ↔ ∃ i ∈ s, p i x) := by
  classical
  refine ⟨(s.filter (fun i => p i x)).card, ?_, ?_⟩
  · unfold count ind
    rw [← Finset.sum_filter]
    simp
  · rw [Finset.card_pos]
    simp [Finset.Nonempty]

private theorem count_mean {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) (a : ℝ)
    (hm : ∀ i ∈ s, P (p i) = a) : E (count s p) = s.card * a := by
  unfold count
  rw [e_sum]
  simp_rw [show ∀ i, E (fun x => ind (p i x)) = P (p i) from fun _ => rfl]
  rw [sum_congr rfl hm]
  simp

private theorem count_second {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) (a : ℝ)
    (hm : ∀ i ∈ s, P (p i) = a)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P (fun x => p i x ∧ p j x) = a^2) :
    E (fun x => count s p x ^ 2) =
      s.card * (a + ((s.card : ℝ) - 1) * a^2) := by
  classical
  have hx (x : Ω) : count s p x ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, ind (p i x ∧ p j x) := by
    unfold count
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h₁ : p i x <;> by_cases h₂ : p j x <;> simp [ind,h₁,h₂]
  simp_rw [hx, e_sum]
  have hh (i) (hi : i ∈ s) :
      (∑ j ∈ s, P (fun x => p i x ∧ p j x)) = a+((s.card : ℝ)-1)*a^2 := by
    rw [← sum_erase_add _ _ hi]
    have hdiag : P (fun x => p i x ∧ p i x) = a := by simpa using hm i hi
    rw [hdiag, sum_congr rfl (fun j hj => hp i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm),
      sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (by have := Finset.card_pos.mpr ⟨i,hi⟩; omega)]
    ring
  change (∑ i ∈ s, ∑ j ∈ s, P (fun x => p i x ∧ p j x)) = _
  rw [sum_congr rfl hh]
  simp [mul_add]

theorem bonferroni {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) (a : ℝ)
    (hm : ∀ i ∈ s, P (p i) = a)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P (fun x => p i x ∧ p j x) = a^2) :
    (s.card : ℝ)*a - (s.card : ℝ)*((s.card : ℝ)-1)*a^2 / 2 ≤
      P (fun x => ∃ i ∈ s, p i x) := by
  classical
  have he : E (fun x => count s p x - (1/2:ℝ)*(count s p x^2 - count s p x)) ≤
      P (fun x => ∃ i ∈ s, p i x) := by
    apply e_mono
    intro x
    obtain ⟨m,hm,hiff⟩ := count_nat s p x
    rw [hm]
    change _ ≤ ind (∃ i ∈ s, p i x)
    rw [ind, ← hiff]
    by_cases h : 0 < m
    · rw [if_pos h]
      by_cases hm : m=1
      · subst m; norm_num
      · have hh : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m from (by omega))
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m-1) (by linarith : (0:ℝ) ≤ m-2)]
    · have hm : m=0 := by omega
      subst m
      norm_num
  rw [e_sub,e_mul,e_sub,count_mean s p a hm,count_second s p a hm hp] at he
  nlinarith only [he]

theorem no_match_le [Nonempty Ω] {ι : Type*} (s : Finset ι) (p : ι → Ω → Prop) (a : ℝ)
    (ha : 0 < (s.card : ℝ)*a) (ham : a ≤ 1)
    (hm : ∀ i ∈ s, P (p i) = a)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P (fun x => p i x ∧ p j x) = a^2) :
    P (fun x => ¬ ∃ i ∈ s, p i x) ≤ 1 / ((s.card : ℝ)*a) := by
  classical
  let m := (s.card : ℝ)*a
  have he : m^2 * P (fun x => ¬ ∃ i ∈ s, p i x) ≤ E (fun x => (count s p x - m)^2) := by
    unfold P
    rw [← e_mul]
    apply e_mono
    intro x
    obtain ⟨n,hc,hi⟩ := count_nat s p x
    rw [hc]
    change m^2 * ind (¬ ∃ i ∈ s, p i x) ≤ _
    rw [ind, ← hi]
    by_cases h : 0<n
    · simp [h,sq_nonneg]
    · have h0 : n=0 := by omega
      subst n
      simp [neg_sq]
  have heq : E (fun x => (count s p x - m)^2) = m * (1-a) := by
    simp_rw [sub_sq]
    rw [e_add,e_sub]
    simp only [show ∀ x, 2 * count s p x * m = (2*m) * count s p x by intro x; ring]
    rw [e_mul,e_const,count_mean s p a hm,count_second s p a hm hp]
    dsimp [m]
    ring
  rw [heq] at he
  have hx : m*(1-a) ≤ m := by
    have hnon : 0 ≤ a := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s.card) h.le
      exact (not_le_of_gt ha) hn
    exact mul_le_of_le_one_right ha.le (by linarith)
  change _ ≤ 1 / m
  apply (le_div_iff₀ ha).2
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [he.trans hx]

end UniformFinite


namespace UniformFinite

open Finset
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem p_nonneg (p : Ω → Prop) : 0 ≤ P p := by
  rw [← e_const (Ω := Ω) 0]
  apply e_mono
  intro x
  unfold ind
  split <;> norm_num

theorem p_le_one (p : Ω → Prop) : P p ≤ 1 := by
  rw [← e_const (Ω := Ω) 1]
  apply e_mono
  intro x
  unfold ind
  split <;> norm_num

theorem p_or_le (p q : Ω → Prop) : P (fun x => p x ∨ q x) ≤ P p + P q := by
  unfold P
  rw [← e_add]
  apply e_mono
  intro x
  by_cases hp : p x <;> by_cases hq : q x <;> norm_num [ind,hp,hq]

theorem p_and_lower (p q : Ω → Prop) :
    1 - P (fun x => ¬p x) - P (fun x => ¬q x) ≤ P (fun x => p x ∧ q x) := by
  have h := p_or_le (fun x => ¬p x) (fun x => ¬q x)
  simp only [← not_and_or, p_compl] at h ⊢
  linarith

theorem p_diff_lower (p q : Ω → Prop) :
    P p - P (fun x => p x ∧ q x) ≤ P (fun x => p x ∧ ¬q x) := by
  have h := p_or_le (fun x => p x ∧ q x) (fun x => p x ∧ ¬q x)
  simp only [← and_or_left, or_not, and_true] at h
  linarith

end UniformFinite

namespace WordEqualityCounting

open WordDictionary OMA.S_mo_373082 UniformFinite
variable {n k : ℕ}

theorem matches_window (w : (Fin n → Fin k)) {i j L : ℕ} (hi : i+L ≤ n) (hj : j+L ≤ n) :
    Matches w i j L hi hj ↔ window (List.ofFn w) i L = window (List.ofFn w) j L := by
  have hi' : i+L ≤ (List.ofFn w).length := by simpa
  have hj' : j+L ≤ (List.ofFn w).length := by simpa
  have hLenI := length_window hi'
  have hLenJ := length_window hj'
  have hget (a : ℕ) (ha : a+L ≤ n) (t : Fin L) (ht : t.val < (window (List.ofFn w) a L).length) :
      (window (List.ofFn w) a L)[t.val] = w (coord a ha t) := by
    simp only [window, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rfl
  constructor
  · intro h
    apply List.ext_getElem (hLenI.trans hLenJ.symm)
    intro t ht ht'
    have hT : t < L := hLenI ▸ ht
    rw [hget i hi ⟨t,hT⟩ ht, hget j hj ⟨t,hT⟩ ht']
    exact h ⟨t,hT⟩
  · intro h t
    have ht : t.val < (window (List.ofFn w) i L).length := hLenI.symm ▸ t.isLt
    have ht' : t.val < (window (List.ofFn w) j L).length := hLenJ.symm ▸ t.isLt
    rw [← hget i hi t ht, ← hget j hj t ht']
    exact List.getElem_of_eq h ht

theorem aligned_matches {i j L : ℕ} {w : (Fin n → Fin k)} (hL : 0 < L)
    (hi : i+1+L ≤ n) (hj : j+1+L ≤ n)
    (h₁ : Matches w i j L (by omega) (by omega))
    (h₂ : Matches w (i+1) (j+1) L hi hj) :
    Matches w i j (L+1) (by omega) (by omega) := by
  intro t
  by_cases h : t.val < L
  · exact h₁ ⟨t.val,h⟩
  · have ht : t.val = L := by have := t.isLt; omega
    let s : Fin L := ⟨L-1,by omega⟩
    have he (a : ℕ) (ha : a+(L+1) ≤ n) (ha' : a+1+L ≤ n) :
        coord a ha t = coord (a+1) ha' s := by
      apply Fin.ext
      change a+t.val = a+1+(L-1)
      omega
    rw [he,he]
    exact h₂ s

def tests (n L i : ℕ) : Finset ℕ := (Finset.range (n+1-L)).erase i

def outside (n L i d : ℕ) : Finset ℕ :=
  (Finset.range (n+1-L)) \ Finset.Ico (i+1-L) (i+d+L)

def inside (n L i d : ℕ) : Finset ℕ :=
  (Finset.range (n+1-L)) ∩ Finset.Ico (i+1-L) (i+d+L)

def MatchesAt (L i j : ℕ) (w : (Fin n → Fin k)) : Prop :=
  if hi : i+L ≤ n then if hj : j+L ≤ n then Matches w i j L hi hj else False
  else False

def Repeats (L i : ℕ) (w : (Fin n → Fin k)) := ∃ j ∈ tests n L i, MatchesAt L i j w

def HasOutside (L i q d : ℕ) (w : (Fin n → Fin k)) := ∃ j ∈ outside n L q d, MatchesAt L i j w

def HasInside (L i q d : ℕ) (w : (Fin n → Fin k)) :=
  ∃ j ∈ (inside n L q d).erase i, MatchesAt L i j w

theorem mem_tests {j i L : ℕ} (hL : L ≤ n) :
    j ∈ tests n L i ↔ j≠i ∧ j+L≤n := by
  simp only [tests, Finset.mem_erase, Finset.mem_range]
  omega

theorem mem_outside {j i L d : ℕ} (hL : L ≤ n) :
    j ∈ outside n L i d ↔ j+L≤n ∧ (j+L ≤ i ∨ i+d+L ≤ j) := by
  simp only [outside,Finset.mem_sdiff,Finset.mem_range,Finset.mem_Ico]
  omega

theorem repeat_window (w : (Fin n → Fin k)) {i L : ℕ} (hi : i+L ≤ n) :
    Repeats L i w ↔ ∃ j, j+L ≤ (List.ofFn w).length ∧ j≠i ∧
      window (List.ofFn w) i L = window (List.ofFn w) j L := by
  simp only [Repeats, mem_tests (show L≤n by omega), List.length_ofFn]
  constructor
  · rintro ⟨j,⟨hne,hj⟩,hm⟩
    exact ⟨j,hj,hne,(matches_window w hi hj).mp (by simpa [MatchesAt,hi,hj] using hm)⟩
  · rintro ⟨j,hj,hne,hm⟩
    exact ⟨j,⟨hne,hj⟩,by simpa [MatchesAt,hi,hj] using (matches_window w hi hj).mpr hm⟩

theorem unique_window (w : (Fin n → Fin k)) {i L : ℕ} (hL : 0 < L) (hi : i+L ≤ n) :
    IsFixed (List.ofFn w) (window (List.ofFn w) i L) ↔ ¬Repeats L i w := by
  have hi' : i+L≤(List.ofFn w).length := by simpa
  have hl := length_window hi'
  rw [repeat_window w hi,isFixed_iff]
  simp only [hl]
  constructor
  · rintro ⟨_,a,ha,he,hu⟩ ⟨j,hj,hne,hm⟩
    exact hne ((hu j hj hm.symm).trans (hu i hi' rfl).symm)
  · intro h
    refine ⟨List.length_pos_iff_ne_nil.mp (hl.symm ▸ hL),i,hi',rfl,?_⟩
    intro j hj hm
    by_contra hne
    exact h ⟨j,hj,hne,hm.symm⟩

theorem repeats_split {i L q d : ℕ} (w : (Fin n → Fin k)) :
    Repeats L i w → HasOutside L i q d w ∨ HasInside L i q d w := by
  rintro ⟨j,hj,hm⟩
  have h := Finset.mem_erase.mp hj
  by_cases hin : j ∈ Finset.Ico (q+1-L) (q+d+L)
  · exact Or.inr ⟨j,Finset.mem_erase.mpr ⟨h.1,Finset.mem_inter.mpr ⟨h.2,hin⟩⟩,hm⟩
  · exact Or.inl ⟨j,Finset.mem_sdiff.mpr ⟨h.2,hin⟩,hm⟩

theorem outside_repeats {i L q d : ℕ} (hL : 0<L) (h : q ≤ i ∧ i ≤ q+d) (w : (Fin n → Fin k)) :
    HasOutside L i q d w → Repeats L i w := by
  rintro ⟨j,hj,hm⟩
  have h₁ := Finset.mem_sdiff.mp hj
  refine ⟨j,Finset.mem_erase.mpr ⟨?_,h₁.1⟩,hm⟩
  rintro rfl
  exact h₁.2 (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

end WordEqualityCounting


namespace WordEqualityCounting

open Finset WordDictionary OMA.S_mo_373082 UniformFinite
variable {n k : ℕ}

private theorem count_prob {p : (Fin n → Fin k) → Prop} {b : ℕ} (hk : 0<k) (hb : b ≤ n)
    (hc : Nat.card {w // p w} = k^(n-b)) :
    P (Ω := Fin n → Fin k) p = ((k : ℝ)^b)⁻¹ := by
  rw [p_card,hc]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hkn : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (k:ℝ)^n = (k:ℝ)^(n-b) * (k:ℝ)^b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hkn.ne'), one_div]

theorem single_prob (hk : 0<k) {i j L : ℕ}
    (hi : i+L ≤ n) (hj : j+L ≤ n) (hne : i ≠ j) :
    P (Ω := Fin n → Fin k) (MatchesAt L i j) = ((k:ℝ)^L)⁻¹ := by
  apply count_prob hk (by omega)
  simpa only [MatchesAt,dif_pos hi,dif_pos hj,Fintype.card_fin] using card_match (A := Fin k) hi hj hne

theorem external_pair_prob (hk : 0<k) {i d L r s : ℕ}
    (hi : i+d+L ≤ n) (h2 : 2*L ≤ n)
    (hr : r ∈ outside n L i d) (hs : s ∈ outside n L i d)
    (hne : i+s ≠ i+d+r) :
    P (Ω := Fin n → Fin k) (fun w => MatchesAt L i r w ∧ MatchesAt L (i+d) s w) = ((k:ℝ)^L)⁻¹ ^ 2 := by
  have hL : L ≤ n := by omega
  have hR := (mem_outside hL).mp hr
  have hS := (mem_outside hL).mp hs
  have hI : i+L ≤ n := by omega
  have hd : Disjoint (block i hI ∪ block (i+d) hi) (block r hR.1 ∪ block s hS.1) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union,mem_block] at hx hy
    rcases hx with h | h <;> rcases hy with hh | hh
    · rcases hR.2 with z | z <;> omega
    · rcases hS.2 with z | z <;> omega
    · rcases hR.2 with z | z <;> omega
    · rcases hS.2 with z | z <;> omega
  have he : ((k:ℝ)^L)⁻¹ ^ 2 = ((k:ℝ)^(2*L))⁻¹ := by
    rw [inv_pow ((k:ℝ)^L), ← pow_mul, Nat.mul_comm]
  rw [he]
  apply count_prob hk h2
  simpa only [MatchesAt,dif_pos hI,dif_pos hi,dif_pos hR.1,dif_pos hS.1,Fintype.card_fin] using
    card_two_external_matches (A := Fin k) hI hi hR.1 hS.1 hd hne

theorem count_tests_le {i L : ℕ} (h : 0<L) : (tests n L i).card ≤ n := by
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (by rw [Finset.card_range]; omega)

theorem count_outside_le {i L d : ℕ} (h : 0<L) : (outside n L i d).card ≤ n := by
  exact (Finset.card_le_card Finset.sdiff_subset).trans (by rw [Finset.card_range]; omega)

theorem card_internal_interval (i L d : ℕ) : (Finset.Ico (i+1-L) (i+d+L)).card ≤ d+2*L := by
  rw [Nat.card_Ico]
  omega

theorem count_inside_le {i j L d : ℕ} : ((inside n L i d).erase j).card ≤ d+2*L :=
  (Finset.card_le_card ((Finset.erase_subset _ _).trans Finset.inter_subset_right)).trans
    (card_internal_interval i L d)

theorem outside_many {i L d : ℕ} (hd : d ≤ 1) :
    n-3*L ≤ (outside n L i d).card := by
  unfold outside
  rw [Finset.card_sdiff,Finset.card_range]
  have h : (Finset.Ico (i+1-L) (i+d+L) ∩ Finset.range (n+1-L)).card ≤ d+2*L :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_internal_interval i L d)
  omega

theorem repeats_le (hk : 0<k) {i L : ℕ} (hL : 0<L) (hi : i+L ≤ n) :
    P (Ω := Fin n → Fin k) (Repeats L i) ≤ (n:ℝ) * ((k:ℝ)^L)⁻¹ := by
  refine (p_union_bound (tests n L i) (MatchesAt L i)).trans ?_
  have hh (j) (hj : j ∈ tests n L i) :
      P (Ω := Fin n → Fin k) (MatchesAt L i j) = ((k:ℝ)^L)⁻¹ := by
    obtain ⟨hne,hj'⟩ := (mem_tests (show L ≤ n by omega)).mp hj
    exact single_prob hk hi hj' hne.symm
  rw [Finset.sum_congr rfl hh]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hh' : ((tests n L i).card:ℝ) ≤ n := by exact_mod_cast count_tests_le (n := n) (i := i) hL
  exact mul_le_mul_of_nonneg_right hh' (by positivity)

theorem inside_le (hk : 0<k) {i q L d : ℕ} (hi : i+L ≤ n) :
    P (Ω := Fin n → Fin k) (HasInside L i q d) ≤ (d+2*L:ℕ) * ((k:ℝ)^L)⁻¹ := by
  refine (p_union_bound ((inside n L q d).erase i) (MatchesAt L i)).trans ?_
  have hM (j) (hj : j ∈ (inside n L q d).erase i) :
      P (Ω := Fin n → Fin k) (MatchesAt L i j) = ((k:ℝ)^L)⁻¹ := by
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    have hN := Finset.mem_range.mp (Finset.mem_inter.mp hj').1
    exact single_prob hk hi (by omega) hne.symm
  rw [Finset.sum_congr rfl hM]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hC : (((inside n L q d).erase i).card:ℝ) ≤ (d+2*L:ℕ) :=
    Nat.cast_le.mpr count_inside_le
  exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem outside_single (hk : 0<k) {i d L j : ℕ} (hL : 0<L) (hi : i+d+L ≤ n)
    (h : i ≤ j ∧ j ≤ i+d) {r : ℕ} (hr : r ∈ outside n L i d) :
    P (Ω := Fin n → Fin k) (MatchesAt L j r) = ((k:ℝ)^L)⁻¹ := by
  have hR := (mem_outside (show L ≤ n by omega)).mp hr
  exact single_prob hk (by omega) hR.1 (by omega)

theorem external_none (hk : 0<k) {i L : ℕ} (hL : 0<L) (hi : i+L ≤ n) (h2 : 2*L ≤ n)
    (hN : 3*L<n) :
    P (Ω := Fin n → Fin k) (fun w => ¬ HasOutside L i i 0 w) ≤ 1 / (((outside n L i 0).card:ℝ)*((k:ℝ)^L)⁻¹) := by
  letI : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0,hk⟩⟩
  let s := outside n L i 0
  have hc : 0<s.card := by
    have hm := outside_many (n := n) (i := i) (L := L) (d := 0) (by omega)
    dsimp [s]
    omega
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  have hone : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply no_match_le s (MatchesAt L i) (((k:ℝ)^L)⁻¹)
  · have hc' : (0:ℝ) < s.card := by exact_mod_cast hc
    positivity
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hone)
  · intro j hj
    exact outside_single hk hL (d := 0) (by omega) (by omega) hj
  · intro r hr j hj hne
    simpa only [Nat.add_zero] using external_pair_prob hk (i := i) (d := 0)
      (by omega) h2 hr hj (by omega)

end WordEqualityCounting

namespace WordEqualityCounting

open Finset WordDictionary OMA.S_mo_373082 UniformFinite
variable {n k : ℕ}

theorem outside_lower (hk : 0<k) {i L : ℕ} (hL : 0<L) (hi : i+1+L ≤ n) (h2 : 2*L ≤ n) :
    let M := ((outside n L i 1).card:ℝ)
    let p := ((k:ℝ)^L)⁻¹
    M*p - M*(M-1)*p^2/2 ≤ P (Ω := Fin n → Fin k) (HasOutside L i i 1) := by
  dsimp
  refine bonferroni _ (MatchesAt L i) _ (fun r hr => outside_single hk (j := i) hL hi ⟨le_rfl,Nat.le_add_right _ _⟩ hr) ?_
  intro r hr s hs hrs
  have hp (x : ℕ) (hx : x ∈ outside n L i 1) : x ∈ outside n L i 0 := by
    rw [mem_outside (show L ≤ n by omega)] at hx ⊢
    omega
  simpa only [Nat.add_zero] using external_pair_prob hk (i := i) (d := 0) (by omega)
    h2 (hp r hr) (hp s hs) (by omega)

theorem outside_both_le (hk : 0<k) {i L : ℕ} (hL : 0<L) (hi : i+1+L ≤ n) (h2 : 2*L ≤ n) :
    P (Ω := Fin n → Fin k) (fun w => HasOutside L i i 1 w ∧ HasOutside L (i+1) i 1 w) ≤
      (n:ℝ)^2 * (((k:ℝ)^L)⁻¹)^2 + (n:ℝ)*((k:ℝ)^(L+1))⁻¹ := by
  classical
  let s := outside n L i 1
  have hc : (s.card:ℝ) ≤ n := by exact_mod_cast count_outside_le (n := n) (i := i) (d := 1) hL
  let p := ((k:ℝ)^L)⁻¹
  let q := ((k:ℝ)^(L+1))⁻¹
  have hK : (0:ℝ)<k := by exact_mod_cast hk
  have hh1 : 0 ≤ p := by dsimp [p]; positivity
  have hh2 : 0 ≤ q := by dsimp [q]; positivity
  have per_r (r : ℕ) (hr : r ∈ s) :
      P (Ω := Fin n → Fin k) (fun w => ∃ t ∈ s, MatchesAt L i r w ∧ MatchesAt L (i+1) t w) ≤
        (s.card:ℝ)*p^2 + q := by
    refine (p_union_bound s (fun t w => MatchesAt L i r w ∧ MatchesAt L (i+1) t w)).trans ?_
    have pair_le (t : ℕ) (ht : t ∈ s) :
        P (Ω := Fin n → Fin k) (fun w => MatchesAt L i r w ∧ MatchesAt L (i+1) t w) ≤ p^2+(if t=r+1 then q else 0) := by
      by_cases h : t=r+1
      · subst t
        rw [if_pos rfl]
        have hR := (mem_outside (show L ≤ n by omega)).mp hr
        have hT := (mem_outside (show L ≤ n by omega)).mp ht
        have hQ : P (Ω := Fin n → Fin k) (MatchesAt (L+1) i r) = q :=
          single_prob hk (by omega) (by omega) (by omega)
        apply le_trans _ (show q ≤ p^2+q from by linarith only [sq_nonneg p])
        rw [← hQ]
        apply p_mono
        intro w hw
        simp only [MatchesAt,dif_pos hi,dif_pos hR.1,dif_pos hT.1,
          dif_pos (show i+L ≤ n by omega),dif_pos (show i+(L+1) ≤ n by omega),
          dif_pos (show r+(L+1) ≤ n by omega)] at hw ⊢
        exact aligned_matches hL hi hT.1 hw.1 hw.2
      · rw [if_neg h,add_zero]
        exact (external_pair_prob hk hi h2 hr ht (by omega)).le
    refine (Finset.sum_le_sum pair_le).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq']
    split <;> linarith
  have hUnion :
      P (Ω := Fin n → Fin k) (fun w => HasOutside L i i 1 w ∧ HasOutside L (i+1) i 1 w) ≤
      P (Ω := Fin n → Fin k) (fun w => ∃ r ∈ s, ∃ t ∈ s, MatchesAt L i r w ∧ MatchesAt L (i+1) t w) :=
    p_mono (fun _ ⟨⟨r,hr,h⟩,t,ht,hh⟩ => ⟨r,hr,t,ht,h,hh⟩)
  refine hUnion.trans ((p_union_bound s _).trans ((Finset.sum_le_sum per_r).trans ?_))
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (s.card:ℝ)*((s.card:ℝ)*p^2+q) ≤ (n:ℝ)^2 * p^2 + (n:ℝ)*q
  have hsq : (s.card:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg p),
    mul_le_mul_of_nonneg_right hc hh2]

theorem good_probability_le (hk : 0<k) {i L : ℕ} (hL : 0<L) (hi : i+1+L ≤ n) (h2 : 2*L ≤ n) :
    let M := ((outside n L i 1).card:ℝ)
    let p := ((k:ℝ)^L)⁻¹
    let q := ((k:ℝ)^(L+1))⁻¹
    P (Ω := Fin n → Fin k) (fun w => Starts (List.ofFn w) i) ≤
      1 - (M*p - M*(M-1)*p^2/2) + ((n:ℝ)^2*p^2 + (n:ℝ)*q) +
        ((1+2*L:ℕ):ℝ)*p := by
  dsimp
  letI : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0,hk⟩⟩
  let A := HasOutside (n := n) (k := k) L i i 1
  let B := Repeats (n := n) (k := k) L (i+1)
  let F := fun w : Fin n → Fin k => Starts (List.ofFn w) i
  have hAB : P (Ω := Fin n → Fin k) (fun w => A w ∧ B w) ≤
      P (Ω := Fin n → Fin k) (fun w => A w ∧ HasOutside L (i+1) i 1 w) +
        P (Ω := Fin n → Fin k) (HasInside L (i+1) i 1) := by
    refine (p_mono (q := fun w => (A w ∧ HasOutside L (i+1) i 1 w) ∨ HasInside L (i+1) i 1 w) ?_).trans (p_or_le _ _)
    rintro w ⟨ha,hb⟩
    exact (repeats_split w hb).imp (fun h => ⟨ha,h⟩) id
  have hmiss : P (Ω := Fin n → Fin k) (fun w => A w ∧ ¬ B w) ≤ 1 - P (Ω := Fin n → Fin k) F := by
    rw [← p_compl]
    apply p_mono
    rintro w ⟨ha,hb⟩
    have hI : i+L ≤ n := by omega
    apply absent_start (w := List.ofFn w) (m := L)
    · simpa
    · exact (repeat_window w hI).mp (outside_repeats hL (d := 1) (by omega) w ha)
    · exact (unique_window w hL hi).mpr hb
  have ha := outside_lower hk hL hi h2
  have hb := outside_both_le hk hL hi h2
  have hc := inside_le (k := k) (q := i) (d := 1) hk hi
  have hd := p_diff_lower A B
  dsimp [A,B,F] at *
  linarith only [ha,hb,hc,hd,hAB,hmiss]

theorem good_probability_ge (hk : 0<k) {i L : ℕ}
    (hL : 2 ≤ L) (hi : i+L ≤ n) (hN : 3*L<n) :
    1 - (n:ℝ)*((k:ℝ)^L)⁻¹ -
      1 / (((outside n (L-1) i 0).card:ℝ)*((k:ℝ)^(L-1))⁻¹) -
      1 / (((outside n (L-1) (i+1) 0).card:ℝ)*((k:ℝ)^(L-1))⁻¹) ≤
      P (Ω := Fin n → Fin k) (fun w => Starts (List.ofFn w) i) := by
  letI : Nonempty (Fin n → Fin k) := ⟨fun _ => ⟨0,hk⟩⟩
  let A := Repeats (n := n) (k := k) L i
  let B := HasOutside (n := n) (k := k) (L-1) i i 0
  let C := HasOutside (n := n) (k := k) (L-1) (i+1) (i+1) 0
  have hF : P (Ω := Fin n → Fin k) (fun w => ¬A w ∧ (B w ∧ C w)) ≤ P (Ω := Fin n → Fin k) (fun w => Starts (List.ofFn w) i) := by
    apply p_mono
    rintro w ⟨ha,hb,hc⟩
    have hil : i+L ≤ (List.ofFn w).length := by simpa
    refine ⟨L, by omega, hil,window_in_dict hL hil ((unique_window w (by omega) hi).mpr ha) ?_ ?_⟩
    · exact (repeat_window w (show i+(L-1) ≤ n by omega)).mp (outside_repeats (by omega) (by omega) w hb)
    · exact (repeat_window w (show i+1+(L-1) ≤ n by omega)).mp (outside_repeats (by omega) (by omega) w hc)
  have hp := p_and_lower (fun w => ¬A w) (fun w => B w ∧ C w)
  have hh := p_or_le (fun w => ¬B w) (fun w => ¬C w)
  simp only [not_not] at hp
  simp only [← not_and_or] at hh
  have ha := repeats_le (k := k) hk (by omega : 0<L) hi
  have hb := external_none (k := k) hk (i := i) (L := L-1) (by omega) (by omega : i+(L-1) ≤ n)
    (by omega) (by omega)
  have hc := external_none (k := k) hk (i := i+1) (L := L-1) (by omega) (by omega : i+1+(L-1) ≤ n)
    (by omega) (by omega)
  dsimp [A,B,C] at *
  linarith only [hp,hh,ha,hb,hc,hF]

end WordEqualityCounting


namespace WordEqualityCounting

open Finset Filter Topology WordDictionary OMA.S_mo_373082 UniformFinite

private theorem avg_starts (n : ℕ) :
    expRho 10000 n = (∑ i ∈ range n, P (fun w : Fin n → Fin 10000 =>
      Starts (List.ofFn w) i)) / (n:ℝ) := by
  classical
  have hi (w : Fin n → Fin 10000) :
      rho (List.ofFn w) = (∑ i ∈ range n, ind (Starts (List.ofFn w) i)) / (n:ℝ) := by
    unfold rho
    rw [dict_card_starts, List.length_ofFn]
    unfold ind
    rw [← Finset.sum_filter]
    simp
  simp only [expRho,hi,P,E,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [Finset.sum_div,div_right_comm]

private theorem probability_average_lower {n L : ℕ} (hn : 0<n) (hL : L ≤ n)
    (h : ∀ i < n-L, (24/25:ℝ) ≤ P (fun w : Fin n → Fin 10000 => Starts (List.ofFn w) i))
    (hr : (99/100:ℝ)*(n:ℝ) ≤ (n:ℝ)-(L:ℝ)) :
    (19/20:ℝ) ≤ expRho 10000 n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [avg_starts,le_div_iff₀ hn']
  have hsub : range (n-L) ⊆ range n := range_mono (Nat.sub_le _ _)
  let p (i : ℕ) := P (fun w : Fin n → Fin 10000 => Starts (List.ofFn w) i)
  have hsum : (∑ i ∈ range (n-L), (24/25:ℝ)) ≤ ∑ i ∈ range n, p i := by
    exact (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => p_nonneg _))
  simp only [sum_const, card_range, nsmul_eq_mul,Nat.cast_sub hL] at hsum
  nlinarith only [hsum,hr,hn']

private theorem probability_average_upper {n L : ℕ} (hn : 0<n) (hL : L ≤ n)
    (h : ∀ i < n-L, P (fun w : Fin n → Fin 10000 => Starts (List.ofFn w) i) ≤ (23/25:ℝ))
    (hr : (L:ℝ) ≤ (n:ℝ)/100) :
    expRho 10000 n ≤ (93/100:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [avg_starts,div_le_iff₀ hn']
  let p (i : ℕ) := P (fun w : Fin n → Fin 10000 => Starts (List.ofFn w) i)
  have hsum : (∑ i ∈ range n, p i) ≤ ∑ i ∈ range n, (if i < n-L then (23/25:ℝ) else 1) := by
    apply sum_le_sum
    intro i _
    split
    · exact h i (by assumption)
    · exact p_le_one _
  have he : range n = range (n-L) ∪ Ico (n-L) n := by
    ext i
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have hd : Disjoint (range (n-L)) (Ico (n-L) n) := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact (not_lt_of_ge (mem_Ico.mp hi').1) (mem_range.mp hi)
  conv at hsum => rhs; rw [he,sum_union hd]
  have hu : (∑ i ∈ range (n-L), (if i < n-L then (23/25:ℝ) else 1)) =
      (∑ _ ∈ range (n-L), (23/25:ℝ)) := sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have hv : (∑ i ∈ Ico (n-L) n, (if i < n-L then (23/25:ℝ) else 1)) =
      (∑ _ ∈ Ico (n-L) n, (1:ℝ)) := sum_congr rfl fun i hi => if_neg (not_lt_of_ge (mem_Ico.mp hi).1)
  rw [hu,hv] at hsum
  have hec : n-(n-L)=L := by omega
  simp only [sum_const,card_range,Nat.card_Ico,hec,nsmul_eq_mul,Nat.cast_sub hL,mul_one] at hsum
  nlinarith only [hsum,hr,hn']

private theorem power_many (m : ℕ) (hm : 1 ≤ m) : 3*(m+1) ≤ 10000^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ j =>
      rw [pow_succ]
      have hi := ih (by omega)
      omega

private theorem high_sample (m : ℕ) (hm : 1 ≤ m) :
    (19/20:ℝ) ≤ expRho 10000 (100*10000^m) := by
  let D : ℕ := 10000^m
  let n : ℕ := 100*D
  let L : ℕ := m+1
  have hD : 3*L ≤ D := power_many m hm
  have hDpos : 0<D := by omega
  have hn : 0<n := by dsimp [n]; omega
  have hsum : 3*L<n := by dsimp [n]; omega
  have hD' : (0:ℝ)<(D:ℝ) := by exact_mod_cast hDpos
  have hN : (n:ℝ)=100*(D:ℝ) := by simp [n]
  have hL' : 3*(L:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD
  have hpow : (10000:ℝ)^m = (D:ℝ) := by simp [D]
  have hpow' : (10000:ℝ)^L = 10000*(D:ℝ) := by
    rw [show L=m+1 from rfl,pow_succ,hpow,mul_comm]
  apply probability_average_lower (n := n) (L := L) hn (by omega)
  · intro i hi
    have hA : i+L ≤ n := by omega
    have hB := good_probability_ge (k := 10000) (by norm_num) (by dsimp [L]; omega) hA hsum
    have hlen : L-1=m := by simp [L]
    have hM (j : ℕ) : 99*D ≤ (outside n (L-1) j 0).card := by
      have hh := outside_many (n := n) (i := j) (L := L-1) (d := 0) (by omega)
      dsimp [n] at hh ⊢
      omega
    have hsmall (j : ℕ) :
        1 / (((outside n (L-1) j 0).card:ℝ)*((10000:ℝ)^(L-1))⁻¹) ≤ 1/99 := by
      rw [show (10000:ℝ)^(L-1) = (D:ℝ) from by rw [hlen,hpow]]
      have hM' : (99:ℝ)*(D:ℝ) ≤ ((outside n (L-1) j 0).card:ℝ) := by exact_mod_cast hM j
      have hh : (99:ℝ) ≤ ((outside n (L-1) j 0).card:ℝ)*(D:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ hD']
        exact hM'
      exact one_div_le_one_div_of_le (by norm_num) hh
    have hfirst : (n:ℝ)*((10000:ℝ)^L)⁻¹ = 1/100 := by
      rw [hN,hpow']
      field_simp
      <;> ring
    norm_num only [Nat.cast_ofNat] at hB
    linarith only [hB,hfirst,hsmall i,hsmall (i+1)]
  · rw [hN]
    linarith only [hL']

private theorem low_sample (m : ℕ) (hm : 1 ≤ m) :
    expRho 10000 (1000*10000^m) ≤ (93/100:ℝ) := by
  let D : ℕ := 10000^m
  let n : ℕ := 1000*D
  let L : ℕ := m+1
  have hD : 3*L ≤ D := power_many m hm
  have hDpos : 0<D := by omega
  have hn : 0<n := by dsimp [n]; omega
  have hsum : 3*L<n := by dsimp [n]; omega
  have hD' : (0:ℝ)<(D:ℝ) := by exact_mod_cast hDpos
  have hN : (n:ℝ)=1000*(D:ℝ) := by simp [n]
  have hL' : 3*(L:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD
  have hpow : (10000:ℝ)^m = (D:ℝ) := by simp [D]
  have hpow' : (10000:ℝ)^L = 10000*(D:ℝ) := by
    rw [show L=m+1 from rfl,pow_succ,hpow,mul_comm]
  let p := ((10000:ℝ)^L)⁻¹
  let q := ((10000:ℝ)^(L+1))⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpD : (D:ℝ)*p = 1/10000 := by
    dsimp [p]
    rw [hpow']
    field_simp
    <;> ring
  have hnp : (n:ℝ)*p=1/10 := by rw [hN,mul_assoc,hpD]; norm_num
  have hnq : (n:ℝ)*q=1/100000 := by
    dsimp [q]
    rw [pow_succ, hpow',hN]
    field_simp
    <;> ring
  apply probability_average_upper (n := n) (L := L) hn (by omega)
  · intro i hi
    have hI : i+1+L ≤ n := by omega
    have hLp : 0<L := by dsimp [L]; omega
    have hG := good_probability_le (k := 10000) (by norm_num) hLp hI (by omega)
    let M : ℝ := (outside n L i 1).card
    change P (fun w : Fin n → Fin 10000 => Starts (List.ofFn w) i) ≤
      1 - (M*p-M*(M-1)*p^2/2) + ((n:ℝ)^2*p^2+(n:ℝ)*q) + ((1+2*L:ℕ):ℝ)*p at hG
    have hMl : 999*D ≤ (outside n L i 1).card := by
      have hh := outside_many (n := n) (i := i) (L := L) (d := 1) (by omega)
      dsimp [n] at hh ⊢
      omega
    have hMu : M ≤ (n:ℝ) := by dsimp [M]; exact_mod_cast count_outside_le (n := n) (i := i) (d := 1) hLp
    have hMl' : (999:ℝ)*(D:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hMl
    have hlow := mul_le_mul_of_nonneg_right hMl' hp
    rw [mul_assoc,hpD] at hlow
    have hhigh := mul_le_mul_of_nonneg_right hMu hp
    rw [hnp] at hhigh
    have hMnon : 0 ≤ M := by dsimp [M]; positivity
    have hMpnon : 0 ≤ M*p := mul_nonneg hMnon hp
    have hMpair : M*(M-1)*p^2 ≤ (1/10:ℝ)^2 := by
      calc
        _ ≤ (M*p)^2 := by nlinarith only [mul_nonneg hMnon (sq_nonneg p)]
        _ ≤ _ := by gcongr
    have hInt : ((1+2*L:ℕ):ℝ) ≤ (D:ℝ) := by exact_mod_cast (show 1+2*L ≤ D from (by omega))
    have hInt' := mul_le_mul_of_nonneg_right hInt hp
    rw [hpD] at hInt'
    have hSQ : (n:ℝ)^2*p^2=(1/10:ℝ)^2 := by rw [← mul_pow,hnp]
    linarith only [hG,hlow,hMpair,hInt',hSQ,hnq]
  · rw [hN]
    linarith only [hL']

private theorem sample_tendsto (a : ℕ) (ha : 0<a) :
    Tendsto (fun m : ℕ => a*10000^(m+1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with m hm
  have hg := power_many (m+1) (by omega)
  have hh : 10000^(m+1) ≤ a*10000^(m+1) :=
    Nat.le_mul_of_pos_left _ ha
  omega

theorem no_limit_at_10000 :
    ¬ (∃ L : ℝ, Tendsto (fun n => expRho 10000 n) atTop (𝓝 L)) := by
  rintro ⟨a,ha⟩
  have hhigh := ha.comp (sample_tendsto 100 (by norm_num))
  have hlow := ha.comp (sample_tendsto 1000 (by norm_num))
  have h1 : (19/20:ℝ) ≤ a :=
    ge_of_tendsto hhigh (Eventually.of_forall fun m => high_sample (m+1) (by omega))
  have h2 : a ≤ (93/100:ℝ) :=
    le_of_tendsto hlow (Eventually.of_forall fun m => low_sample (m+1) (by omega))
  linarith

end WordEqualityCounting

open Filter Topology

theorem RandomWordLimit.no_limit_at_10000 :
    ¬ (∃ L : ℝ, Tendsto (fun n => OMA.S_mo_373082.expRho 10000 n) atTop (𝓝 L)) :=
  WordEqualityCounting.no_limit_at_10000
