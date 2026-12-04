import TenFiveReducedFourCaseModel
import TenFiveFourCaseCoreUnsat

namespace PentagramTenFiveGeometricScope

open Finset OrderedSupportBound PentagramTwentyOneDrawing PentagramGeometryAtoms

theorem scope_impossible_by_four_cases {B : Drawing} {G : Chart B} {a : Fin 21} (S : Scope G a) : False := by
  obtain ⟨A,core,units⟩ := PentagramTenFiveReducedGeometryLink.scope_has_reduced_four_case_model S
  exact PentagramTenFiveFourCaseRup.coreUnsat ⟨A,PentagramTenFiveFourCaseInput.of_old_and_units core units⟩

theorem ten_direction_five_parallel_impossible_by_four_cases {B : Drawing} (G : Chart B) (a : Fin 21)
    (ten : ((univ : Finset (Fin 21)).image G.slope).card = 10)
    (five : ((univ : Finset (Fin 21)).filter (fun l => G.slope l = G.slope a)).card = 5) : False := by
  obtain ⟨_,⟨S⟩⟩ := PentagramTenFiveReducedGeometryLink.ten_five_scope_of_chart G a ten five
  exact scope_impossible_by_four_cases S

#print axioms ten_direction_five_parallel_impossible_by_four_cases

end PentagramTenFiveGeometricScope
