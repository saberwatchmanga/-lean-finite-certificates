import Std

namespace CircularT24

abbrev Point := Fin 24
abbrev Arrangement := Point → Point
abbrev Moves := List (Point × Point)

/-- A transposition exchanges (a) and (b); the case (a=b) is harmless. -/
def swap (a b x : Point) : Point :=
  if x = a then b else if x = b then a else x

def moves : Moves → Arrangement
  | [], x => x
  | (a,b) :: rest, x => swap a b (moves rest x)

def shifted (p : Arrangement) (k x : Point) : Point := p x + k

/-- Every arrangement can be sorted, up to rotation, using at most this many swaps. -/
def IsBound (limit : Nat) : Prop :=
  ∀ p : Arrangement, (∀ a b, p a = p b → a = b) →
    ∃ k : Point, ∃ s : Moves, s.length ≤ limit ∧ ∀ x, moves s x = shifted p k x

def witness (x : Point) : Point :=
  #[10,12,9,14,21,0,22,2,17,11,13,16,3,4,8,5,20,15,6,19,1,18,23,7][x.val]

theorem witnessInjective : ∀ a b, witness a = witness b → a = b := by decide

def orbitMin (p : Arrangement) : Nat → Point → Point
  | 0, x => x
  | n+1, x =>
    let rest := orbitMin p n (p x)
    if x ≤ rest then x else rest

def reps (k : Point) : List Point :=
  (#[[0, 19], [0, 1, 3], [0, 17], [0, 10, 21],
     [0, 9], [0, 5, 7], [0, 14], [0, 1, 4],
     [0, 6], [0, 12, 13], [0, 15], [0, 4, 7],
     [0, 18], [0, 1, 3], [0, 1], [0, 8, 14],
     [0, 23], [0, 1, 2], [0, 12], [0, 11, 20],
     [0, 16], [0, 10, 20], [0, 9], [0, 3, 22]] : Array (List Point))[k.val]

private theorem labelOrbit {p label : Arrangement} (h : ∀ x, label (p x) = label x)
    (n : Nat) (x : Point) : label (orbitMin p n x) = label x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [orbitMin]
    split
    · rfl
    · exact (ih (p x)).trans (h x)

private def merge (label : Arrangement) (a b x : Point) : Point :=
  if label x = label a then label b else label x

private theorem mergeSwap (label : Arrangement) (a b x : Point) :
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
private theorem representatives (s : Moves) :
    ∃ label : Arrangement, ∃ lost : List Point,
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

private theorem lostBound (s : Moves) (k : Point)
    (heq : ∀ x, moves s x = shifted witness k x)
    (hcert : ∀ x : Point, orbitMin (shifted witness k) 23 x ∈ reps k)
    (hcount : (reps k).length ≤ 3) :
    21 ≤ s.length := by
  obtain ⟨label,lost,hsize,hfix,hpreserve⟩ := representatives s
  let kept := (List.finRange 24).filter (fun x => !lost.contains x)
  let removed := (List.finRange 24).filter (fun x => lost.contains x)
  have keptNodup : kept.Nodup :=
    (List.nodup_finRange 24).sublist List.filter_sublist
  have removedNodup : removed.Nodup :=
    (List.nodup_finRange 24).sublist List.filter_sublist
  have removedLe : removed.length ≤ lost.length :=
    removedNodup.length_le_of_subset (fun _ hx => by
      simpa [removed] using (List.mem_filter.1 hx).2)
  have keptLe : kept.length ≤ 3 := by
    let f := orbitMin (shifted witness k) 23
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
      (l₂ := reps k) (fun _ hx => by
        obtain ⟨x, _, hEq⟩ := List.mem_map.1 hx
        rw [← hEq]
        exact hcert x)
    simpa using Nat.le_trans le hcount
  have partition := (List.filter_append_perm (fun x => lost.contains x) (List.finRange 24)).length_eq
  change (removed ++ kept).length = (List.finRange 24).length at partition
  simp only [List.length_append, List.length_finRange] at partition
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem witnessOrbitCertificate : ∀ k x, orbitMin (shifted witness k) 23 x ∈ reps k := by decide

theorem witnessRepresentativeCount : ∀ k, (reps k).length ≤ 3 := by decide

theorem witnessRequiresTwentyOne (k : Point) (s : Moves)
    (heq : ∀ x, moves s x = shifted witness k x) : 21 ≤ s.length :=
  lostBound s k heq (witnessOrbitCertificate k) (witnessRepresentativeCount k)

private theorem imagePerm (p : Arrangement) (h : ∀ a b, p a = p b → a = b) :
    ((List.finRange 24).map p).Perm (List.finRange 24) := by
  let image := (List.finRange 24).map p
  have hnodup : image.Nodup := mapNodupOn (List.nodup_finRange 24)
    (fun a _ b _ heq => h a b heq)
  have hfull (x : Point) : x ∈ image := by
    by_cases hx : x ∈ image
    · exact hx
    · exfalso
      have hsubset : image ⊆ (List.finRange 24).erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hx (heq ▸ hy)
        exact ((List.nodup_finRange 24).mem_erase_iff.2 ⟨hne,List.mem_finRange y⟩)
      have hle := hnodup.length_le_of_subset hsubset
      rw [List.length_erase_of_mem (List.mem_finRange x)] at hle
      simp [image] at hle
  apply List.perm_iff_count.2
  intro x
  rw [hnodup.count, (List.nodup_finRange 24).count]
  simp [hfull x, List.mem_finRange x]

private theorem natSumPerm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [List.sum_cons, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem arrangementSum (p : Arrangement) (hp : ∀ a b, p a = p b → a = b) :
    ((List.finRange 24).map fun x => (p x).val).sum = 276 := by
  have h := natSumPerm ((imagePerm p hp).map Fin.val)
  simpa [List.map_map, Function.comp_def] using h.trans (by decide)

private def displacement (p : Arrangement) (x : Point) : Point := x - p x

private theorem shiftedDisplacement (p : Arrangement) (x : Point) :
    shifted p (displacement p x) x = x := by
  apply Fin.ext
  have hx := x.isLt
  have hp := (p x).isLt
  simp only [shifted, displacement, Fin.val_add, Fin.val_sub]
  omega

private theorem displacementSum (p : Arrangement) (xs : List Point) :
    (((xs.map fun x => (displacement p x).val).sum +
      (xs.map fun x => (p x).val).sum) % 24) = ((xs.map Fin.val).sum % 24) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := congrArg Fin.val (shiftedDisplacement p x)
    simp only [shifted, Fin.val_add] at hx
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem twoFixed (p : Arrangement) (hp : ∀ a b, p a = p b → a = b) :
    ∃ a b : Point, a ≠ b ∧ ∃ k : Point, shifted p k a = a ∧ shifted p k b = b := by
  classical
  by_cases two : ∃ a b : Point, a ≠ b ∧ ∃ k : Point, shifted p k a = a ∧ shifted p k b = b
  · exact two
  · exfalso
    have hd : ∀ a b : Point, displacement p a = displacement p b → a = b := by
      intro a b h
      by_cases heq : a = b
      · exact heq
      · have hb := shiftedDisplacement p b
        rw [← h] at hb
        exact False.elim (two ⟨a,b,heq,displacement p a,shiftedDisplacement p a,hb⟩)
    have h := displacementSum p (List.finRange 24)
    rw [arrangementSum (displacement p) hd, arrangementSum p hp] at h
    exact (by decide : ¬ ((276 + 276) % 24 = ((List.finRange 24).map Fin.val).sum % 24)) h

private theorem swapInvolution (a b x : Point) : swap a b (swap a b x) = x := by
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

private theorem factor (xs : List Point) (p : Arrangement)
    (hp : ∀ a b, p a = p b → a = b) (hfixed : ∀ x, x ∉ xs → p x = x) :
    ∃ s : Moves, s.length ≤ xs.length - 1 ∧ ∀ x, moves s x = p x := by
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
      · let q : Arrangement := fun x => swap a (p a) (p x)
        have hq (x y : Point) (h : q x = q y) : x = y := by
          have h' := congrArg (swap a (p a)) h
          exact hp x y (by simpa [q, swapInvolution] using h')
        have hqfixed (x : Point) (hx : x ∉ b :: tail) : q x = x := by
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

theorem upperBound : IsBound 21 := by
  intro p hp
  obtain ⟨a,b,hab,k,ha,hb⟩ := twoFixed p hp
  let points := List.finRange 24
  let free := (points.erase a).erase b
  have hbmem : b ∈ points.erase a :=
    (List.mem_erase_of_ne (Ne.symm hab)).2 (List.mem_finRange b)
  have hsize : free.length = 22 := by
    simp only [free, List.length_erase_of_mem hbmem,
      List.length_erase_of_mem (List.mem_finRange a), points, List.length_finRange]
  have hfix (x : Point) (hx : x ∉ free) : shifted p k x = x := by
    by_cases hxa : x = a
    · exact hxa ▸ ha
    · by_cases hxb : x = b
      · exact hxb ▸ hb
      · exact False.elim (hx ((List.mem_erase_of_ne hxb).2
          ((List.mem_erase_of_ne hxa).2 (List.mem_finRange x))))
  have hshift (x y : Point) (h : shifted p k x = shifted p k y) : x = y := by
    apply hp
    apply Fin.ext
    have h' := congrArg Fin.val h
    simp only [shifted, Fin.val_add] at h'
    have hx := (p x).isLt
    have hy := (p y).isLt
    omega
  obtain ⟨s,hs,h⟩ := factor free (shifted p k) hshift hfix
  exact ⟨k,s, by simpa [hsize] using hs,h⟩

/-- The circular sorting number for arbitrary transpositions on 24 labels is 21. -/
theorem t24 : IsBound 21 ∧ ∀ bound, IsBound bound → 21 ≤ bound := by
  refine ⟨upperBound, ?_⟩
  intro bound h
  obtain ⟨k,s,hs,hcert⟩ := h witness witnessInjective
  exact Nat.le_trans (witnessRequiresTwentyOne k s hcert) hs

#print axioms t24

end CircularT24
