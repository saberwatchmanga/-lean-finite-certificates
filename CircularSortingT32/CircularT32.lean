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

namespace CircularT32

open CircularSorting

def witness (x : Point 32) : Point 32 :=
  #[4, 13, 19, 26, 23, 30, 8, 1, 7, 14, 16, 25, 20, 29, 3, 10, 12, 5, 27, 18, 31, 22, 0, 9, 15, 6, 24, 17, 28, 21, 11, 2][x.val]

theorem witnessInjective : ∀ a b, witness a = witness b → a = b := by decide

-- The remainder is the cycle root. The quotient is the distance to it.
def table : Array (Array Nat) :=
  #[#[0, 160, 544, 832, 960, 384, 256, 192, 224, 896, 704, 320, 640, 128, 864, 736, 672, 416, 480, 512, 608, 64, 32, 928, 768, 288, 800, 448, 28, 96, 352, 576],
     #[0, 672, 64, 864, 608, 928, 288, 96, 8, 256, 352, 192, 448, 512, 640, 224, 544, 320, 800, 19, 32, 416, 704, 384, 576, 128, 160, 832, 768, 736, 480, 896],
     #[0, 672, 544, 384, 224, 32, 960, 416, 160, 128, 928, 800, 608, 288, 64, 640, 96, 448, 896, 736, 704, 512, 576, 832, 480, 192, 26, 768, 352, 864, 320, 256],
     #[0, 128, 544, 480, 672, 160, 288, 704, 8, 72, 200, 256, 12, 32, 320, 64, 96, 40, 384, 168, 576, 136, 512, 44, 416, 104, 640, 608, 224, 448, 352, 192],
     #[0, 480, 576, 768, 160, 608, 320, 640, 960, 416, 832, 928, 288, 512, 672, 704, 16, 448, 384, 224, 800, 96, 192, 544, 256, 864, 64, 128, 32, 896, 736, 352],
     #[0, 64, 224, 384, 128, 416, 288, 320, 768, 896, 544, 672, 736, 256, 800, 15, 608, 576, 32, 864, 160, 512, 448, 832, 192, 704, 26, 480, 96, 58, 640, 352],
     #[0, 512, 352, 32, 736, 768, 896, 7, 96, 832, 960, 160, 288, 64, 864, 608, 576, 192, 544, 480, 800, 416, 928, 640, 448, 320, 256, 672, 384, 704, 224, 128],
     #[0, 1, 257, 33, 353, 5, 865, 641, 609, 161, 545, 32, 769, 385, 577, 833, 481, 801, 289, 449, 897, 129, 673, 513, 705, 417, 225, 737, 65, 97, 321, 193],
     #[0, 160, 320, 352, 896, 672, 640, 544, 448, 512, 832, 192, 960, 704, 224, 416, 608, 736, 384, 64, 576, 128, 480, 768, 800, 256, 32, 288, 928, 29, 96, 864],
     #[0, 192, 512, 3, 32, 448, 896, 416, 672, 128, 384, 544, 800, 928, 832, 320, 640, 864, 64, 288, 704, 608, 160, 96, 24, 352, 224, 256, 480, 768, 736, 576],
     #[0, 768, 192, 832, 800, 576, 640, 896, 544, 416, 256, 864, 96, 928, 960, 480, 320, 512, 608, 704, 448, 32, 288, 736, 384, 352, 224, 27, 672, 160, 64, 128],
     #[0, 736, 2, 640, 34, 608, 96, 288, 160, 576, 384, 66, 256, 192, 14, 800, 480, 512, 128, 64, 416, 768, 98, 448, 704, 544, 672, 352, 320, 32, 130, 224],
     #[0, 832, 192, 576, 608, 448, 544, 736, 352, 672, 416, 480, 32, 704, 128, 96, 960, 17, 768, 320, 512, 224, 64, 256, 928, 800, 640, 896, 384, 864, 288, 160],
     #[0, 640, 32, 448, 4, 576, 512, 416, 736, 9, 96, 544, 672, 128, 384, 224, 352, 800, 768, 288, 704, 480, 160, 192, 73, 320, 608, 137, 41, 64, 105, 256],
     #[0, 320, 352, 544, 448, 416, 160, 672, 512, 928, 864, 704, 384, 736, 96, 640, 224, 64, 960, 32, 768, 480, 128, 23, 608, 800, 192, 288, 896, 576, 832, 256],
     #[0, 736, 2, 384, 288, 480, 256, 96, 640, 352, 10, 672, 416, 448, 74, 576, 64, 138, 42, 768, 106, 512, 608, 224, 192, 544, 128, 32, 704, 320, 160, 170],
     #[0, 256, 96, 64, 640, 192, 512, 608, 864, 352, 32, 384, 672, 13, 160, 928, 736, 576, 416, 128, 960, 544, 768, 832, 480, 800, 896, 288, 704, 224, 320, 448],
     #[0, 1, 128, 97, 96, 224, 321, 320, 64, 193, 33, 65, 256, 481, 449, 192, 385, 17, 288, 129, 417, 352, 49, 257, 32, 289, 225, 160, 513, 353, 545, 161],
     #[0, 640, 288, 448, 64, 256, 384, 128, 736, 32, 320, 11, 416, 896, 800, 864, 224, 544, 928, 96, 576, 768, 960, 512, 672, 704, 352, 480, 832, 160, 192, 608],
     #[0, 32, 384, 224, 288, 480, 352, 672, 800, 64, 256, 736, 704, 192, 576, 864, 160, 448, 608, 512, 640, 96, 544, 928, 416, 25, 768, 320, 896, 832, 30, 128],
     #[0, 1, 768, 928, 640, 352, 96, 736, 416, 800, 672, 608, 448, 576, 896, 288, 32, 544, 320, 128, 160, 704, 192, 864, 960, 512, 480, 384, 64, 832, 256, 224],
     #[0, 1, 257, 160, 256, 512, 608, 448, 225, 192, 544, 352, 224, 97, 320, 128, 33, 161, 65, 480, 20, 384, 416, 64, 288, 672, 129, 640, 193, 576, 32, 96],
     #[0, 384, 288, 352, 224, 608, 448, 736, 128, 256, 480, 64, 512, 192, 928, 32, 320, 800, 832, 160, 576, 544, 22, 704, 640, 896, 960, 768, 864, 96, 416, 672],
     #[0, 1, 704, 352, 129, 192, 576, 640, 768, 224, 672, 416, 448, 128, 97, 33, 384, 320, 18, 256, 96, 160, 64, 32, 608, 512, 65, 800, 288, 480, 736, 544],
     #[0, 864, 320, 640, 384, 832, 32, 736, 512, 64, 544, 288, 12, 192, 128, 352, 416, 256, 608, 576, 928, 160, 800, 896, 768, 704, 448, 96, 960, 224, 672, 480],
     #[0, 1, 2, 224, 130, 66, 33, 258, 32, 290, 322, 160, 514, 482, 352, 256, 98, 194, 128, 192, 96, 288, 450, 34, 64, 418, 226, 354, 320, 384, 162, 386],
     #[0, 800, 192, 96, 512, 928, 224, 768, 832, 864, 10, 704, 640, 160, 608, 544, 256, 480, 320, 672, 64, 288, 384, 128, 896, 32, 352, 736, 416, 576, 960, 448],
     #[0, 288, 224, 96, 544, 352, 128, 640, 256, 9, 10, 202, 416, 74, 192, 384, 672, 32, 512, 106, 170, 64, 480, 576, 42, 320, 138, 448, 608, 704, 160, 736],
     #[0, 1, 353, 801, 257, 545, 289, 97, 833, 961, 929, 673, 897, 417, 193, 321, 865, 33, 609, 225, 481, 641, 769, 577, 705, 385, 513, 449, 737, 65, 129, 161],
     #[0, 640, 2, 192, 320, 96, 128, 416, 352, 258, 608, 226, 66, 576, 32, 448, 290, 34, 130, 480, 288, 512, 194, 160, 98, 224, 544, 64, 256, 162, 384, 31],
     #[0, 160, 960, 896, 416, 704, 6, 64, 736, 544, 224, 128, 512, 832, 192, 768, 256, 928, 480, 288, 352, 384, 608, 96, 864, 448, 640, 800, 672, 320, 576, 32],
     #[0, 1, 224, 736, 97, 672, 64, 32, 96, 480, 544, 320, 193, 448, 256, 512, 352, 129, 192, 161, 608, 21, 65, 128, 288, 704, 160, 384, 416, 640, 576, 33]]

def root (k x : Point 32) : Point 32 :=
  ⟨table[k.val]![x.val]! % 32, by omega⟩

def rank (k x : Point 32) : Nat := table[k.val]![x.val]! / 32

def rootList (k : Point 32) : List (Point 32) :=
  ((List.finRange 32).filter fun x => decide (rank k x = 0))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 15000 in
theorem certificate :
    ∀ k x : Point 32, root k x ∈ rootList k ∧
      root k (shifted witness k x) = root k x ∧
      (rank k x = 0 → root k x = x) ∧
      (rank k x ≠ 0 → rank k (shifted witness k x) < rank k x) := by decide

theorem representativeCount : ∀ k : Point 32, (rootList k).length ≤ 3 := by decide

theorem lowerBound : ∀ bound, IsBound (size := 32) bound → 29 ≤ bound := by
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

theorem t32 : IsBound (size := 32) 29 ∧ ∀ bound, IsBound (size := 32) bound → 29 ≤ bound :=
  ⟨CircularSorting.upperBound (size := 32) (by decide), lowerBound⟩

#print axioms t32

end CircularT32
