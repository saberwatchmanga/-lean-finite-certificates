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

def orbitMin (p : (Arrangement size)) : Nat → (Point size) → (Point size)
  | 0, x => x
  | n+1, x =>
    let rest := orbitMin p n (p x)
    if x ≤ rest then x else rest

private theorem labelOrbit {p label : (Arrangement size)} (h : ∀ x, label (p x) = label x)
    (n : Nat) (x : (Point size)) : label (orbitMin p n x) = label x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [orbitMin]
    split
    · rfl
    · exact (ih (p x)).trans (h x)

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

theorem certificateLower (p : (Arrangement size)) (s : (Moves size)) (k : (Point size)) (steps : Nat)
    (reps : List (Point size)) (heq : ∀ x, moves s x = shifted p k x)
    (hcert : ∀ x : (Point size), orbitMin (shifted p k) steps x ∈ reps) :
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
    let f := orbitMin (shifted p k) steps
    have hinvar : ∀ x, label (f x) = label x := by
      apply labelOrbit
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

end CircularSorting

namespace CircularT26

open CircularSorting

def witness (x : Point 26) : Point 26 :=
  #[10, 7, 16, 11, 15, 17, 5, 2, 13, 20, 6, 0, 19, 4, 18, 12, 8, 24, 21, 14, 3, 22, 9, 23, 25, 1][x.val]

theorem witnessInjective : ∀ a b, witness a = witness b → a = b := by decide

def reps (k : Point 26) : List (Point 26) :=
  (#[[0, 23], [0, 2, 6], [0, 5], [0, 12, 15],
     [0, 10], [0, 7, 19], [0, 6], [0, 1, 2],
     [0, 16], [0, 4, 13], [0, 1], [0, 3, 11],
     [0, 2], [0, 11, 22], [0, 5], [0, 4, 9],
     [0, 1], [0, 13, 20], [0, 3], [0, 12, 17],
     [0, 1], [0, 8, 20], [0, 14], [0, 3, 18],
     [0, 25], [0, 21, 24]] : Array (List (Point 26)))[k.val]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem witnessOrbitCertificate :
    ∀ k x : Point 26, orbitMin (shifted witness k) 25 x ∈ reps k := by decide

theorem witnessRepresentativeCount : ∀ k : Point 26, (reps k).length ≤ 3 := by decide

theorem witnessRequiresTwentyThree (k : Point 26) (s : Moves 26)
    (heq : ∀ x, moves s x = shifted witness k x) : 23 ≤ s.length := by
  have h := certificateLower witness s k 25 (reps k) heq (witnessOrbitCertificate k)
  have hc := witnessRepresentativeCount k
  omega

theorem upperBoundTwentyThree : IsBound (size := 26) 23 :=
  CircularSorting.upperBound (size := 26) (by decide)

/-- The arbitrary-transposition circular sorting number at order 26 is 23. -/
theorem t26 : IsBound (size := 26) 23 ∧ ∀ bound, IsBound (size := 26) bound → 23 ≤ bound := by
  refine ⟨upperBoundTwentyThree, ?_⟩
  intro bound h
  obtain ⟨k,s,hs,hcert⟩ := h witness witnessInjective
  exact Nat.le_trans (witnessRequiresTwentyThree k s hcert) hs

#print axioms t26

end CircularT26
