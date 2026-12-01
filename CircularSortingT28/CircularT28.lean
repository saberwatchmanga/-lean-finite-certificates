import Std

namespace CircularSorting

abbrev Point (size : Nat) := Fin size
abbrev Arrangement (size : Nat) := Point size → Point size
abbrev Moves (size : Nat) := List (Point size × Point size)

variable {size : Nat}

/-- A transposition exchanges (a) and (b); the case (a=b) is harmless. -/
def swap (a b x : (Point size)) : (Point size) :=
  if x = a then b else if x = b then a else x

def moves : (Moves size) → (Arrangement size)
  | [], x => x
  | (a,b) :: rest, x => swap a b (moves rest x)

def shifted (p : (Arrangement size)) (k x : (Point size)) : (Point size) := p x + k

/-- Every arrangement can be sorted, up to rotation, using at most this many swaps. -/
def IsBound (limit : Nat) : Prop :=
  ∀ p : (Arrangement size), (∀ a b, p a = p b → a = b) →
    ∃ k : (Point size), ∃ s : (Moves size), s.length ≤ limit ∧ ∀ x, moves s x = shifted p k x

private def merge (label : (Arrangement size)) (a b x : (Point size)) : (Point size) :=
  if label x = label a then label b else label x

private theorem mergeSwap (label : (Arrangement size)) (a b x : (Point size)) :
    merge label a b (swap a b x) = merge label a b x := by
  by_cases ha : x = a
  · subst x
    by_cases hb : label b = label a
    · simp [merge, swap, hb]
    · simp [merge, swap, hb]
  · by_cases hb : x = b
    · subst x
      by_cases he : label b = label a <;> simp [merge, swap, ha, he]
    · simp [merge, swap, ha, hb]

/-- A sequence of swaps connects at most one previously separate label per swap. -/
private theorem representatives (s : (Moves size)) :
    ∃ label : (Arrangement size), ∃ lost : List (Point size),
      lost.length ≤ s.length ∧
      (∀ x, x ∉ lost → label x = x) ∧
      (∀ x, label (moves s x) = label x) := by
  induction s with
  | nil => exact ⟨id, [], by simp, fun _ _ => rfl, fun _ => rfl⟩
  | cons pair tail ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨label,lost,hsize,hfix,hpreserve⟩ := ih
    refine ⟨merge label a b, label a :: lost, by simpa using hsize, ?_, ?_⟩
    · intro x hx
      have hx' := hfix x (fun hx' => hx (List.mem_cons_of_mem _ hx'))
      have hne : x ≠ label a := fun h => hx (List.mem_cons.2 (.inl h))
      simp [merge, hx', hne]
    · intro x
      change merge label a b (swap a b (moves tail x)) = merge label a b x
      rw [mergeSwap]
      simp [merge, hpreserve]

private theorem mapNodupOn {α β : Type} {xs : List α} {f : α → β}
    (hn : xs.Nodup) (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.1 hn
    apply List.nodup_cons.2
    constructor
    · intro hm
      obtain ⟨b, hb, heq⟩ := List.mem_map.1 hm
      have hab := hi b (List.mem_cons_of_mem _ hb) a List.mem_cons_self heq
      exact hne (hab ▸ hb)
    · exact ih hn (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem certificateLower (p rep : Arrangement size) (s : Moves size) (k : Point size)
    (reps : List (Point size)) (heq : ∀ x, moves s x = shifted p k x)
    (hcert : ∀ x, rep x ∈ reps)
    (hlabels : ∀ label : Arrangement size, (∀ x, label (shifted p k x) = label x) →
      ∀ x, label (rep x) = label x) :
    size - reps.length ≤ s.length := by
  obtain ⟨label,lost,hsize,hfix,hpreserve⟩ := representatives s
  let kept := (List.finRange size).filter (fun x => !lost.contains x)
  let removed := (List.finRange size).filter (fun x => lost.contains x)
  have keptNodup : kept.Nodup :=
    (List.nodup_finRange size).sublist List.filter_sublist
  have removedNodup : removed.Nodup :=
    (List.nodup_finRange size).sublist List.filter_sublist
  have removedLe : removed.length ≤ lost.length :=
    removedNodup.length_le_of_subset (fun _ hx => by
      simpa [removed] using (List.mem_filter.1 hx).2)
  have keptLe : kept.length ≤ reps.length := by
    let f := rep
    have hinvar : ∀ x, label (f x) = label x := by
      apply hlabels label
      intro x
      rw [← heq]
      exact hpreserve x
    have injectiveOn : ∀ a ∈ kept, ∀ b ∈ kept, f a = f b → a = b := by
      intro a ha b hb hab
      have ha' : a ∉ lost := by simpa [kept] using (List.mem_filter.1 ha).2
      have hb' : b ∉ lost := by simpa [kept] using (List.mem_filter.1 hb).2
      calc
        a = label a := (hfix a ha').symm
        _ = label (f a) := (hinvar a).symm
        _ = label (f b) := congrArg label hab
        _ = label b := hinvar b
        _ = b := hfix b hb'
    have le := (mapNodupOn keptNodup injectiveOn).length_le_of_subset
      (l₂ := reps) (fun _ hx => by
        obtain ⟨x, _, hEq⟩ := List.mem_map.1 hx
        rw [← hEq]
        exact hcert x)
    simpa using le
  have partition := (List.filter_append_perm (fun x => lost.contains x) (List.finRange size)).length_eq
  change (removed ++ kept).length = (List.finRange size).length at partition
  simp only [List.length_append, List.length_finRange] at partition
  omega

private theorem imagePerm (p : (Arrangement size)) (h : ∀ a b, p a = p b → a = b) :
    ((List.finRange size).map p).Perm (List.finRange size) := by
  let image := (List.finRange size).map p
  have hnodup : image.Nodup := mapNodupOn (List.nodup_finRange size)
    (fun a _ b _ heq => h a b heq)
  have hfull (x : (Point size)) : x ∈ image := by
    by_cases hx : x ∈ image
    · exact hx
    · exfalso
      have hsubset : image ⊆ (List.finRange size).erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hx (heq ▸ hy)
        exact ((List.nodup_finRange size).mem_erase_iff.2 ⟨hne,List.mem_finRange y⟩)
      have hle := hnodup.length_le_of_subset hsubset
      rw [List.length_erase_of_mem (List.mem_finRange x)] at hle
      simp [image] at hle
      have := x.isLt
      omega
  apply List.perm_iff_count.2
  intro x
  rw [hnodup.count, (List.nodup_finRange size).count]
  simp [hfull x, List.mem_finRange x]

private theorem natSumPerm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [List.sum_cons, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem swapInvolution (a b x : (Point size)) : swap a b (swap a b x) = x := by
  by_cases hab : a = b
  · subst b
    by_cases h : x = a <;> simp [swap,h]
  · by_cases ha : x = a
    · subst x
      simp [swap, Ne.symm hab]
    · by_cases hb : x = b
      · subst x
        simp [swap, ha]
      · simp [swap,ha,hb]

private theorem factor (xs : List (Point size)) (p : (Arrangement size))
    (hp : ∀ a b, p a = p b → a = b) (hfixed : ∀ x, x ∉ xs → p x = x) :
    ∃ s : (Moves size), s.length ≤ xs.length - 1 ∧ ∀ x, moves s x = p x := by
  induction xs generalizing p with
  | nil =>
    exact ⟨[], by simp, fun x => (hfixed x (by simp)).symm⟩
  | cons a xs ih =>
    cases xs with
    | nil =>
      refine ⟨[],by simp,?_⟩
      intro x
      change x = p x
      by_cases hx : x = a
      · subst x
        by_cases heq : a = p a
        · exact heq
        · have h := hfixed (p a) (by simpa using Ne.symm heq)
          exact hp a (p a) h.symm
      · exact (hfixed x (by simpa using hx)).symm
    | cons b tail =>
      by_cases ha : p a = a
      · obtain ⟨s,hsize,hs⟩ := ih p hp (fun x hx => by
          by_cases heq : x = a
          · exact heq ▸ ha
          · exact hfixed x (by simp [heq,hx]))
        exact ⟨s, by simp at hsize ⊢; omega, hs⟩
      · let q : (Arrangement size) := fun x => swap a (p a) (p x)
        have hq (x y : (Point size)) (h : q x = q y) : x = y := by
          have h' := congrArg (swap a (p a)) h
          exact hp x y (by simpa [q, swapInvolution] using h')
        have hqfixed (x : (Point size)) (hx : x ∉ b :: tail) : q x = x := by
          by_cases heq : x = a
          · subst x
            simp [q,swap,ha]
          · have hpx := hfixed x (by simp [heq,hx])
            have hne : x ≠ p a := fun h => heq (hp x a (hpx.trans h))
            simp [q,swap,hpx,heq,hne]
        obtain ⟨s,hsize,hs⟩ := ih q hq hqfixed
        refine ⟨(a,p a)::s, by simp at hsize ⊢; omega, ?_⟩
        intro x
        change swap a (p a) (moves s x) = p x
        rw [hs]
        exact swapInvolution a (p a) (p x)


private def displacement (p : Arrangement size) (x : Point size) : Point size := x - p x

private theorem shiftedDisplacement (p : Arrangement size) (x : Point size) :
    shifted p (displacement p x) x = x := by
  apply Fin.ext
  have hx := x.isLt
  have hp := (p x).isLt
  simp only [shifted, displacement, Fin.val_add, Fin.val_sub]
  rw [Nat.add_mod_mod]
  have hsum : (p x).val + (size - (p x).val + x.val) = size + x.val := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hx]

private theorem displacementSum (p : Arrangement size) (xs : List (Point size)) :
    (((xs.map fun x => (displacement p x).val).sum +
      (xs.map fun x => (p x).val).sum) % size) = ((xs.map Fin.val).sum % size) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := congrArg Fin.val (shiftedDisplacement p x)
    simp only [shifted, Fin.val_add] at hx
    simp only [List.map_cons, List.sum_cons]
    let a := ((xs.map fun x => (displacement p x).val).sum)
    let b := ((xs.map fun x => (p x).val).sum)
    let d := (displacement p x).val
    let t := (p x).val
    let c := (xs.map Fin.val).sum
    change ((d+a)+(t+b))%size=(x.val+c)%size
    change (a+b)%size=c%size at ih
    change (t+d)%size=x.val at hx
    have h : (d+a)+(t+b)=(t+d)+(a+b) := by ac_rfl
    rw [h, Nat.add_mod (t+d) (a+b) size, hx, ih]
    rw [Nat.add_comm x.val (c % size), Nat.mod_add_mod, Nat.add_comm c x.val]

private theorem twoFixed (p : Arrangement size) (hp : ∀ a b, p a = p b → a = b)
    (hres : let sum := ((List.finRange size).map Fin.val).sum
            (sum + sum) % size ≠ sum % size) :
    ∃ a b : Point size, a ≠ b ∧ ∃ k : Point size, shifted p k a = a ∧ shifted p k b = b := by
  classical
  by_cases two : ∃ a b : Point size, a ≠ b ∧ ∃ k : Point size, shifted p k a = a ∧ shifted p k b = b
  · exact two
  · exfalso
    have hd : ∀ a b : Point size, displacement p a = displacement p b → a = b := by
      intro a b h
      by_cases heq : a = b
      · exact heq
      · have hb := shiftedDisplacement p b
        rw [← h] at hb
        exact False.elim (two ⟨a,b,heq,displacement p a,shiftedDisplacement p a,hb⟩)
    have h := displacementSum p (List.finRange size)
    have hs₁ := natSumPerm ((imagePerm p hp).map Fin.val)
    have hs₂ := natSumPerm ((imagePerm (displacement p) hd).map Fin.val)
    simp only [List.map_map, Function.comp_def] at hs₁ hs₂
    rw [hs₁, hs₂] at h
    exact hres h

private theorem shiftInjective (p : Arrangement size) (hp : ∀ a b, p a = p b → a = b)
    (k : Point size) : ∀ x y, shifted p k x = shifted p k y → x = y := by
  intro x y h
  apply hp
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [shifted, Fin.val_add] at h'
  have hx := (p x).isLt
  have hy := (p y).isLt
  have hk := k.isLt
  have modCase (a : Nat) (ha : a < size) : (a+k.val)%size =
      if a+k.val<size then a+k.val else a+k.val-size := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [modCase _ hx, modCase _ hy] at h'
  split at h' <;> split at h' <;> omega

theorem upperBound (hres : let sum := ((List.finRange size).map Fin.val).sum
                           (sum + sum) % size ≠ sum % size) :
    IsBound (size := size) (size-3) := by
  intro p hp
  obtain ⟨a,b,hab,k,ha,hb⟩ := twoFixed p hp hres
  let points := List.finRange size
  let free := (points.erase a).erase b
  have hbmem : b ∈ points.erase a :=
    (List.mem_erase_of_ne (Ne.symm hab)).2 (List.mem_finRange b)
  have hsize : free.length = size-2 := by
    simp only [free, List.length_erase_of_mem hbmem,
      List.length_erase_of_mem (List.mem_finRange a), points, List.length_finRange]
    omega
  have hfix (x : Point size) (hx : x ∉ free) : shifted p k x = x := by
    by_cases hxa : x = a
    · exact hxa ▸ ha
    · by_cases hxb : x = b
      · exact hxb ▸ hb
      · exact False.elim (hx ((List.mem_erase_of_ne hxb).2
          ((List.mem_erase_of_ne hxa).2 (List.mem_finRange x))))
  obtain ⟨s,hs,h⟩ := factor free (shifted p k) (shiftInjective p hp k) hfix
  exact ⟨k,s, by omega,h⟩

theorem labelsAlongRanks {size : Nat} (p rep label : Arrangement size)
    (rank : Point size → Nat)
    (hp : ∀ x, label (p x) = label x)
    (hr : ∀ x, rep (p x) = rep x)
    (hz : ∀ x, rank x = 0 → rep x = x)
    (hd : ∀ x, rank x ≠ 0 → rank (p x) < rank x)
    (x : Point size) : label (rep x) = label x := by
  by_cases zero : rank x = 0
  · rw [hz x zero]
  · rw [← hr x]
    exact (labelsAlongRanks p rep label rank hp hr hz hd (p x)).trans (hp x)
termination_by rank x
decreasing_by exact hd x zero

end CircularSorting

namespace CircularT28

open CircularSorting

def witness (x : Point 28) : Point 28 :=
  #[0, 2, 4, 7, 3, 14, 1, 5, 19, 15, 23, 21, 6, 18, 25, 22, 9, 24, 27, 10, 16, 8, 17, 20, 12, 26, 13, 11][x.val]

theorem witnessInjective : ∀ a b, witness a = witness b → a = b := by decide

-- The remainder is the cycle root. The quotient is the distance to it.
def table : Array (Array Nat) :=
  #[#[0, 1, 729, 673, 701, 617, 29, 645, 365, 197, 309, 421, 57, 505, 589, 169, 225, 113, 477, 337, 253, 393, 141, 281, 85, 561, 533, 449],
     #[0, 672, 392, 644, 4, 364, 420, 448, 616, 252, 196, 84, 476, 140, 14, 336, 224, 560, 28, 112, 588, 280, 56, 308, 168, 532, 42, 504],
     #[0, 364, 728, 672, 336, 308, 700, 7, 112, 644, 56, 252, 140, 448, 504, 560, 280, 616, 392, 168, 420, 84, 196, 224, 532, 28, 588, 476],
     #[0, 140, 476, 672, 4, 112, 32, 448, 420, 532, 644, 252, 560, 308, 28, 196, 588, 84, 504, 336, 364, 280, 392, 23, 224, 168, 616, 56],
     #[0, 588, 392, 476, 728, 532, 560, 700, 364, 672, 140, 448, 168, 252, 616, 84, 280, 28, 504, 644, 20, 196, 224, 336, 308, 420, 56, 112],
     #[0, 84, 532, 336, 196, 700, 6, 56, 168, 504, 28, 280, 308, 420, 560, 644, 588, 112, 224, 672, 476, 448, 22, 392, 140, 364, 252, 616],
     #[0, 532, 588, 336, 448, 224, 728, 700, 504, 420, 560, 672, 12, 308, 364, 28, 56, 616, 252, 84, 196, 392, 168, 140, 280, 476, 112, 644],
     #[0, 336, 56, 168, 112, 420, 6, 532, 174, 308, 84, 28, 504, 476, 140, 364, 16, 196, 34, 224, 118, 392, 280, 90, 252, 448, 146, 62],
     #[0, 364, 252, 308, 420, 168, 84, 588, 700, 56, 336, 392, 224, 560, 196, 280, 476, 448, 616, 644, 20, 504, 140, 28, 48, 112, 532, 672],
     #[0, 504, 448, 112, 196, 560, 252, 308, 28, 672, 224, 476, 168, 420, 280, 140, 84, 588, 56, 19, 364, 616, 22, 532, 644, 336, 50, 392],
     #[0, 364, 168, 3, 56, 616, 59, 112, 392, 448, 644, 31, 336, 28, 140, 84, 308, 87, 476, 280, 252, 504, 560, 196, 588, 420, 224, 532],
     #[0, 1, 532, 308, 616, 476, 224, 140, 560, 420, 252, 644, 196, 29, 588, 504, 112, 168, 280, 19, 84, 47, 28, 336, 364, 448, 392, 56],
     #[0, 364, 112, 448, 224, 644, 168, 532, 476, 308, 560, 672, 728, 140, 336, 196, 84, 504, 700, 420, 28, 56, 392, 252, 24, 588, 616, 280],
     #[0, 616, 84, 672, 168, 420, 280, 560, 196, 28, 224, 308, 504, 700, 252, 588, 140, 56, 532, 476, 644, 21, 112, 448, 364, 336, 26, 392],
     #[0, 196, 392, 3, 308, 28, 112, 616, 56, 224, 252, 644, 448, 336, 672, 84, 168, 280, 364, 588, 420, 59, 31, 140, 560, 476, 532, 504],
     #[0, 252, 392, 3, 227, 280, 140, 59, 168, 420, 10, 196, 143, 308, 171, 448, 112, 224, 199, 364, 31, 115, 255, 87, 84, 336, 28, 56],
     #[0, 336, 476, 168, 420, 504, 616, 84, 112, 196, 252, 224, 560, 644, 672, 280, 728, 588, 308, 392, 448, 56, 532, 140, 28, 700, 364, 27],
     #[0, 84, 476, 140, 224, 168, 588, 644, 8, 252, 336, 364, 308, 672, 14, 392, 532, 700, 560, 56, 196, 448, 616, 280, 112, 420, 504, 28],
     #[0, 112, 560, 224, 308, 336, 56, 504, 392, 364, 448, 11, 616, 420, 672, 644, 168, 700, 728, 28, 84, 280, 532, 476, 588, 196, 252, 140],
     #[0, 672, 588, 224, 168, 5, 336, 280, 112, 364, 84, 532, 504, 392, 56, 420, 28, 448, 18, 700, 308, 644, 140, 560, 252, 476, 196, 616],
     #[0, 448, 252, 3, 196, 84, 56, 364, 672, 392, 588, 644, 140, 616, 532, 560, 476, 504, 308, 280, 700, 28, 420, 168, 224, 336, 112, 31],
     #[0, 672, 112, 28, 364, 308, 224, 280, 448, 476, 168, 588, 420, 616, 560, 15, 140, 17, 532, 56, 504, 700, 196, 644, 336, 84, 252, 392],
     #[0, 588, 224, 616, 420, 112, 532, 168, 84, 9, 336, 700, 28, 56, 476, 672, 644, 308, 280, 448, 364, 252, 728, 504, 560, 392, 196, 140],
     #[0, 252, 140, 168, 4, 420, 84, 28, 144, 392, 364, 60, 280, 13, 116, 504, 32, 476, 336, 448, 88, 196, 308, 532, 56, 224, 172, 112],
     #[0, 224, 28, 3, 308, 560, 476, 252, 700, 168, 532, 140, 56, 392, 364, 672, 588, 112, 644, 504, 84, 336, 420, 616, 728, 448, 196, 280],
     #[0, 1, 29, 56, 28, 224, 253, 57, 309, 112, 197, 196, 84, 141, 14, 113, 281, 280, 168, 85, 169, 252, 42, 308, 140, 336, 225, 337],
     #[0, 28, 2, 140, 56, 112, 308, 168, 644, 252, 364, 700, 84, 224, 504, 560, 196, 616, 448, 672, 532, 336, 588, 476, 392, 420, 728, 280],
     #[0, 1, 84, 56, 112, 476, 28, 140, 588, 336, 672, 252, 504, 448, 308, 196, 616, 420, 560, 364, 224, 168, 644, 392, 280, 25, 532, 700]]

def root (k x : Point 28) : Point 28 :=
  ⟨table[k.val]![x.val]! % 28, by omega⟩

def rank (k x : Point 28) : Nat := table[k.val]![x.val]! / 28

def rootList (k : Point 28) : List (Point 28) :=
  ((List.finRange 28).filter fun x => decide (rank k x = 0))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
theorem certificate :
    ∀ k x : Point 28, root k x ∈ rootList k ∧
      root k (shifted witness k x) = root k x ∧
      (rank k x = 0 → root k x = x) ∧
      (rank k x ≠ 0 → rank k (shifted witness k x) < rank k x) := by decide

theorem representativeCount : ∀ k : Point 28, (rootList k).length ≤ 3 := by decide

theorem lowerBound : ∀ bound, IsBound (size := 28) bound → 25 ≤ bound := by
  intro bound h
  obtain ⟨k,s,hs,heq⟩ := h witness witnessInjective
  have hc := certificateLower witness (root k) s k (rootList k) heq
    (fun x => (certificate k x).1)
    (fun label inv =>
      labelsAlongRanks (shifted witness k) (root k) label (rank k) inv
        (fun x => (certificate k x).2.1)
        (fun x => (certificate k x).2.2.1)
        (fun x => (certificate k x).2.2.2))
  have hn := representativeCount k
  omega

theorem t28 : IsBound (size := 28) 25 ∧ ∀ bound, IsBound (size := 28) bound → 25 ≤ bound :=
  ⟨CircularSorting.upperBound (size := 28) (by decide), lowerBound⟩

#print axioms t28

end CircularT28
