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

namespace CircularT22

open CircularSorting

def witness (x : Point 22) : Point 22 :=
  #[2, 16, 11, 4, 10, 5, 9, 18, 19, 8, 13, 20, 17, 7, 12, 3, 6, 21, 1, 14, 15, 0][x.val]

theorem witnessInjective : ∀ a b, witness a = witness b → a = b := by decide

-- The remainder is the cycle root. The quotient is the distance to it.
def table : Array (Array Nat) :=
  #[#[0, 220, 440, 352, 330, 5, 176, 264, 132, 154, 308, 418, 66, 286, 88, 374, 198, 44, 242, 110, 396, 22],
     #[0, 44, 2, 374, 110, 352, 330, 176, 242, 9, 308, 88, 46, 264, 286, 132, 198, 22, 24, 154, 220, 66],
     #[0, 110, 308, 66, 440, 198, 44, 176, 352, 264, 242, 22, 418, 286, 14, 220, 374, 132, 88, 396, 154, 330],
     #[0, 1, 287, 3, 133, 44, 221, 47, 22, 45, 89, 23, 199, 111, 265, 243, 67, 309, 155, 331, 177, 25],
     #[0, 1, 66, 45, 155, 243, 132, 22, 23, 221, 89, 88, 199, 110, 133, 44, 111, 67, 265, 287, 309, 177],
     #[0, 396, 154, 88, 220, 352, 286, 418, 176, 66, 330, 110, 22, 44, 264, 198, 132, 242, 308, 19, 20, 374],
     #[0, 22, 176, 418, 88, 132, 308, 198, 440, 264, 396, 110, 44, 13, 242, 286, 66, 154, 220, 374, 352, 330],
     #[0, 1, 2, 90, 288, 46, 244, 112, 310, 88, 44, 68, 24, 200, 178, 66, 222, 266, 332, 156, 22, 134],
     #[0, 66, 44, 3, 198, 352, 264, 220, 374, 154, 418, 286, 25, 330, 110, 308, 132, 242, 176, 22, 88, 396],
     #[0, 1, 2, 155, 45, 198, 66, 220, 88, 132, 22, 242, 67, 133, 176, 89, 111, 110, 44, 23, 24, 154],
     #[0, 110, 176, 44, 88, 418, 220, 242, 264, 330, 132, 286, 440, 374, 22, 396, 16, 352, 308, 198, 66, 154],
     #[0, 132, 22, 198, 308, 110, 352, 7, 8, 242, 44, 264, 374, 418, 154, 176, 88, 66, 396, 220, 330, 286],
     #[0, 396, 418, 132, 22, 220, 374, 308, 286, 264, 154, 176, 330, 66, 440, 15, 110, 198, 88, 44, 242, 352],
     #[0, 154, 2, 286, 176, 352, 22, 132, 220, 110, 198, 11, 242, 66, 308, 418, 396, 264, 330, 374, 44, 88],
     #[0, 110, 2, 178, 24, 176, 132, 220, 88, 22, 198, 66, 44, 90, 46, 134, 264, 112, 156, 154, 242, 68],
     #[0, 1, 154, 110, 132, 286, 176, 66, 242, 23, 198, 44, 220, 22, 308, 15, 59, 330, 81, 88, 264, 37],
     #[0, 308, 88, 154, 4, 66, 176, 264, 352, 110, 286, 220, 242, 330, 198, 396, 22, 418, 440, 374, 132, 44],
     #[0, 286, 88, 374, 44, 22, 66, 132, 176, 396, 198, 264, 12, 110, 154, 242, 308, 330, 18, 418, 220, 352],
     #[0, 88, 374, 22, 154, 110, 132, 352, 308, 176, 198, 418, 66, 44, 330, 286, 396, 17, 242, 220, 440, 264],
     #[0, 110, 198, 132, 66, 220, 6, 44, 176, 242, 10, 374, 286, 88, 264, 22, 154, 352, 330, 396, 308, 418],
     #[0, 1, 243, 265, 133, 287, 199, 177, 111, 221, 419, 397, 45, 309, 441, 23, 155, 89, 375, 67, 331, 353],
     #[0, 418, 374, 3, 264, 286, 66, 220, 44, 242, 352, 132, 330, 88, 154, 396, 308, 198, 22, 110, 176, 21]]

def root (k x : Point 22) : Point 22 :=
  ⟨table[k.val]![x.val]! % 22, by omega⟩

def rank (k x : Point 22) : Nat := table[k.val]![x.val]! / 22

def rootList (k : Point 22) : List (Point 22) :=
  ((List.finRange 22).filter fun x => decide (rank k x = 0))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
theorem certificate :
    ∀ k x : Point 22, root k x ∈ rootList k ∧
      root k (shifted witness k x) = root k x ∧
      (rank k x = 0 → root k x = x) ∧
      (rank k x ≠ 0 → rank k (shifted witness k x) < rank k x) := by decide

theorem representativeCount : ∀ k : Point 22, (rootList k).length ≤ 3 := by decide

theorem lowerBound : ∀ bound, IsBound (size := 22) bound → 19 ≤ bound := by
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

theorem t22 : IsBound (size := 22) 19 ∧ ∀ bound, IsBound (size := 22) bound → 19 ≤ bound :=
  ⟨CircularSorting.upperBound (size := 22) (by decide), lowerBound⟩

#print axioms t22

end CircularT22
