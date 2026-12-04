import RowPathMatchingParity
import NineDirectionRowPath
import NineDirectionBandMatching
import NineDirectionLabeledStars
import TwoReplacementCapacity
import PairedNonuseScope
import TransverseChartExists

namespace PentagramFiveRowMatchingExclusion

open Finset OrderedSupportBound PentagramTwentyOneDrawing PentagramGeometryAtoms
open PentagramDirectionCapacity PentagramNineDirectionGeometryScope PentagramNineDirectionBands
open PentagramNineDirectionRowLabels PentagramNineDirectionRowPath PentagramNineDirectionBandMatching
open PentagramRowPathMatchingParity PentagramTwoReplacementCapacity
open PentagramPairedNonuseScope
open OMA.S_oeis_a356252 PentagramCore PentagramTransverseChartExists

variable {B : Drawing} {G : Chart B} (S : Scope B G)

private noncomputable def bandMap {a b : Fin 5}
    (adjacent : Adjacent (labelRank S.rowOrder a) (labelRank S.rowOrder b)) (l : Fin 21) : Fin 21 := by
  classical
  exact if outside : S.color l ≠ S.inside then (unique_band_mate S adjacent outside).exists.choose else l

private theorem bandMap_spec {a b : Fin 5}
    (adjacent : Adjacent (labelRank S.rowOrder a) (labelRank S.rowOrder b))
    {l : Fin 21} (outside : S.color l ≠ S.inside) :
    S.color (bandMap S adjacent l) ≠ S.inside ∧ BandMate S a b l (bandMap S adjacent l) := by
  classical
  unfold bandMap
  rw [dif_pos outside]
  exact (unique_band_mate S adjacent outside).exists.choose_spec

private theorem ordinary_interior : ∀ order : Fin 3, ∃ a b c : Fin 5,
    a ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Adjacent (labelRank order a) (labelRank order b) ∧
      Adjacent (labelRank order a) (labelRank order c) := by decide

set_option maxHeartbeats 5000000 in
/-- An interior five-star row forces the same support pair into both neighboring
bands. Three different rows would then contain that pair. -/
theorem scope_impossible (S : Scope B G) : False := by
  classical
  obtain ⟨a, b, c, ordinary, ab, ac, bc, adjAB, adjAC⟩ := ordinary_interior S.rowOrder
  obtain ⟨e, path⟩ := five_user_row_path S a ordinary
  let r := (S.rowLine a).val
  let star (i : Fin 5) : Fin 24 := (e i).val
  let C (i : Fin 5) := (B.supports (star i)).erase r
  have starUses (i : Fin 5) : r ∈ B.supports (star i) := (mem_filter.mp (e i).property).2
  have size (i : Fin 5) : (C i).card = 4 := by
    change ((B.supports (star i)).erase r).card = 4
    rw [card_erase_of_mem (starUses i), (rules B).1]
  have starNe {i j : Fin 5} (ne : i ≠ j) : star i ≠ star j :=
    fun eq => ne (e.injective (Subtype.ext eq))
  have inter_of_adjacent {i j : Fin 5} (adjacent : Adjacent i j) : (C i ∩ C j).card = 1 := by
    have pair := (path i j).mpr adjacent
    have two : (B.supports (star i) ∩ B.supports (star j)).card = 2 := pair.2.2.2
    have common : r ∈ B.supports (star i) ∩ B.supports (star j) := mem_inter.mpr ⟨starUses i, starUses j⟩
    have equal : C i ∩ C j = (B.supports (star i) ∩ B.supports (star j)).erase r := by
      ext l
      simp [C, and_left_comm]
    rw [equal, card_erase_of_mem common, two]
  have separate (i j : Fin 5) (ne : i ≠ j) (far : ¬ Adjacent i j) : Disjoint (C i) (C j) := by
    apply disjoint_left.mpr
    intro l li lj
    obtain ⟨lr, first⟩ := mem_erase.mp li
    have second := (mem_erase.mp lj).2
    have low : 1 < common B.supports (star i, star j) := one_lt_card_iff.mpr
      ⟨l, r, mem_inter.mpr ⟨first, second⟩, mem_inter.mpr ⟨starUses i, starUses j⟩, lr⟩
    have high := (rules B).2.1 (star i) (star j) (starNe ne)
    have two : common B.supports (star i, star j) = 2 := Nat.le_antisymm high (by omega)
    exact far ((path i j).mp ⟨(e i).property, (e j).property, starNe ne, two⟩)
  obtain ⟨x, y, xy, x1, y1, forced⟩ := forced_private_pair C size
    (inter_of_adjacent (show Adjacent 0 1 from Or.inl rfl))
    (inter_of_adjacent (show Adjacent 1 2 from Or.inl rfl)) separate
  have outside {i : Fin 5} {l : Fin 21} (hl : l ∈ C i) : S.color l ≠ S.inside := by
    obtain ⟨different, used⟩ := mem_erase.mp hl
    have cr := (mem_filter.mp (S.rowLine a).property).2
    intro inside
    exact different (S.distinct (star i) used (starUses i) (inside.trans cr.symm))
  have toOutside {l : Fin 21} (hl : l ∈ C 0 ∪ C 1) : S.color l ≠ S.inside :=
    (mem_union.mp hl).elim outside outside
  have band_has_pair {d : Fin 5} (ad : a ≠ d)
      (adjacent : Adjacent (labelRank S.rowOrder a) (labelRank S.rowOrder d)) :
      BandMate S a d x y := by
    have inv (l : Fin 21) (hl : l ∈ C 0 ∪ C 1) : bandMap S adjacent (bandMap S adjacent l) = l := by
      have spec := bandMap_spec S adjacent (toOutside hl)
      exact (unique_band_mate S adjacent spec.1).unique (bandMap_spec S adjacent spec.1)
        ⟨toOutside hl, spec.2.symm⟩
    have nofix (l : Fin 21) (hl : l ∈ C 0 ∪ C 1) : bandMap S adjacent l ≠ l :=
      (bandMap_spec S adjacent (toOutside hl)).2.1.symm
    have fits (l : Fin 21) (hl : l ∈ C 0 ∪ C 1) :
        ∃ i, l ∈ C i ∧ bandMap S adjacent l ∈ C i := by
      have spec := bandMap_spec S adjacent (toOutside hl)
      obtain ⟨⟨s, sa, sl, sm⟩, _⟩ := (band_mate_iff_row_presence S ad spec.2.1).mp spec.2
      obtain ⟨i, hi⟩ := e.surjective ⟨s, mem_filter.mpr ⟨mem_univ _, (uses_row_iff S s a).mp sa⟩⟩
      have value : star i = s := congrArg Subtype.val hi
      have cr := (mem_filter.mp (S.rowLine a).property).2
      have lr : l ≠ r := fun eq => toOutside hl (eq.symm ▸ cr)
      have mr : bandMap S adjacent l ≠ r := fun eq => spec.1 (eq.symm ▸ cr)
      exact ⟨i, mem_erase.mpr ⟨lr, value.symm ▸ sl⟩, mem_erase.mpr ⟨mr, value.symm ▸ sm⟩⟩
    have matchEq := forced (bandMap S adjacent) inv nofix fits
    exact matchEq ▸ (bandMap_spec S adjacent (outside x1)).2
  obtain ⟨⟨sa, aRow, ax, ay⟩, ⟨sb, bRow, bx, by_⟩⟩ :=
    (band_mate_iff_row_presence S ab xy).mp (band_has_pair ab adjAB)
  obtain ⟨_, ⟨sc, cRow, cx, cy⟩⟩ := (band_mate_iff_row_presence S ac xy).mp (band_has_pair ac adjAC)
  have aNeB : sa ≠ sb := fun h => ab (aRow.symm.trans (h ▸ bRow))
  have aNeC : sa ≠ sc := fun h => ac (aRow.symm.trans (h ▸ cRow))
  have bNeC : sb ≠ sc := fun h => bc (bRow.symm.trans (h ▸ cRow))
  let supporters := users B.supports x ∩ users B.supports y
  have subset : ({sa, sb, sc} : Finset (Fin 24)) ⊆ supporters := by
    intro q h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ax⟩, mem_filter.mpr ⟨mem_univ _, ay⟩⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, bx⟩, mem_filter.mpr ⟨mem_univ _, by_⟩⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, cx⟩, mem_filter.mpr ⟨mem_univ _, cy⟩⟩
  have atLeast := card_le_card subset
  have atMost : supporters.card ≤ 2 := co_use_at_most_two B.supports (rules B).2.1 (rules B).2.2 xy
  have three : ({sa, sb, sc} : Finset (Fin 24)).card = 3 := by
    rw [card_insert_of_notMem (by simp [aNeB, aNeC]), card_insert_of_notMem (by simp [bNeC]), card_singleton]
  rw [three] at atLeast
  exact (by omega : False)

theorem not_nine_slopes (chart : Chart B) : ((univ : Finset (Fin 21)).image chart.slope).card ≠ 9 := by
  intro nine
  obtain ⟨S⟩ := of_nine_slopes chart nine
  exact scope_impossible S

theorem at_least_ten_slopes (G : Chart B) : 10 ≤ ((univ : Finset (Fin 21)).image G.slope).card := by
  have lower := at_least_nine_slopes B G
  have notNine := not_nine_slopes G
  omega

/-- The direction bound applies to an actual witness of the problem's predicate. -/
theorem of_canDraw (h : CanDraw 24 21) : ∃ D : Drawing, ∃ G : Chart D,
    10 ≤ ((univ : Finset (Fin 21)).image G.slope).card := by
  obtain ⟨D⟩ := ofCanDraw h
  let s : Fin 24 := 0
  have multiple : 1 < (D.supports s).card := by rw [(rules D).1]; decide
  obtain ⟨l, m, sl, sm, lm⟩ := one_lt_card_iff.mp multiple
  obtain ⟨i, _, il⟩ := mem_image.mp sl
  obtain ⟨j, _, jm⟩ := mem_image.mp sm
  have different : i ≠ j := fun e => lm (il.symm.trans ((congrArg (D.index s) e).trans jm))
  obtain ⟨first, second⟩ := mark_on_both_diagonals (D.crossingOnDiagonals s) different
  obtain ⟨G, _⟩ := exists_normalized_chart D lm sl sm
    (il ▸ D.covers s i first) (jm ▸ D.covers s j second)
  exact ⟨D, G, at_least_ten_slopes G⟩

/-- A drawing with five rows must have a transverse support that either has
twenty partners or misses at least one of those rows. -/
theorem not_all_missing_partners_outside (G : Chart B) {A : Finset (Fin 21)} {r : ℝ}
    (size : A.card = 5) (rows : ∀ l, l ∈ A ↔ G.slope l = r)
    (full : ∀ l, l ∉ A → (supportPartners B.supports l).card = 19)
    (withRows : ∀ l, l ∉ A → ∀ a ∈ A, a ∈ supportPartners B.supports l) : False := by
  obtain ⟨S⟩ := of_transverse_supports_missing_one_outside_partner G size rows full withRows
  exact scope_impossible S

/-- If seven transverse pairs are parallel, the two remaining transverse
supports are co-used by a pentagram. -/
theorem singleton_contact_forced (G : Chart B) {A : Finset (Fin 21)} {r : ℝ}
    (size : A.card = 5) (rows : ∀ l, l ∈ A ↔ G.slope l = r)
    (outside : (Fin 7 × Fin 2) ⊕ Fin 2 ≃ {l : Fin 21 // l ∉ A})
    (parallel : ∀ i, G.slope (outside (.inl (i, 0))).val = G.slope (outside (.inl (i, 1))).val) :
    ∃ s, (outside (.inr 0)).val ∈ B.supports s ∧ (outside (.inr 1)).val ∈ B.supports s := by
  by_contra no
  obtain ⟨S⟩ := of_seven_parallel_pairs_without_singleton_contact G size rows outside parallel
    (fun s h k => no ⟨s, h, k⟩)
  exact scope_impossible S

#print axioms scope_impossible
#print axioms not_nine_slopes
#print axioms at_least_ten_slopes
#print axioms of_canDraw
#print axioms not_all_missing_partners_outside
#print axioms singleton_contact_forced

end PentagramFiveRowMatchingExclusion
