import Mathlib

namespace TruncatedGaussianBound

/-- The precision matrix Q = Σ⁻¹ of size n. -/
noncomputable def Q (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then (n : ℝ) - ((i : ℕ) : ℝ) else if (i : ℕ) + (j : ℕ) + 1 ≤ n then 1 else 0

/-- The quadratic form xᵀ Q x. -/
noncomputable def quad (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Q n i j * x i * x j

/-- The unnormalised Gaussian density exp(-xᵀQx/2). -/
noncomputable def dens (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(quad n x) / 2)

/-- The closed positive orthant {x | x ≥ 0}. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- E[ ∑ᵢ Q i i X_i² | X ≥ 0 ] for X ~ N(0, Q⁻¹). -/
noncomputable def condMoment (n : ℕ) : ℝ :=
  (∫ x in orthant n, (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) /
    (∫ x in orthant n, dens n x)

end TruncatedGaussianBound

namespace TruncatedGaussianBound.Proof

open MeasureTheory Set Filter
open scoped Topology ENNReal
open TruncatedGaussianBound

private abbrev Point (n : ℕ) := Fin n → ℝ

private noncomputable def μ (n : ℕ) : Measure (Point n) := volume.restrict (orthant n)

private theorem orthant_measurable (n : ℕ) : MeasurableSet (orthant n) := by
  rw [show orthant n = ⋂ i : Fin n, {x : Point n | 0 ≤ x i} by ext x; simp [orthant]]
  exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (measurable_pi_apply i))

private noncomputable def diagonal (n : ℕ) (x : Point n) : ℝ := ∑ i, Q n i i * x i ^ 2

private noncomputable def energy (n : ℕ) (t : ℝ) (x : Point n) : ℝ := Real.exp (-t * quad n x)

private theorem regular_quad (n : ℕ) : Continuous (quad n) := by
  unfold quad
  fun_prop

private theorem regular_diag (n : ℕ) : Continuous (diagonal n) := by
  unfold diagonal
  fun_prop

private theorem regular_energy (n : ℕ) (t : ℝ) : Continuous (energy n t) := by
  unfold energy
  have h := regular_quad n
  fun_prop

private theorem Q_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ Q n i j := by
  classical
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  unfold Q
  split <;> first | linarith | split <;> norm_num

private theorem Q_diagonal (n : ℕ) (i : Fin n) : Q n i i = (n : ℝ) - i.val := by
  simp [Q]

private theorem Q_diag_ge_one (n : ℕ) (i : Fin n) : 1 ≤ Q n i i := by
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  rw [Q_diagonal]
  linarith

private theorem diag_bounds (n : ℕ) (x : Point n) (hx : x ∈ orthant n) :
    (∑ i, x i ^ 2) ≤ diagonal n x ∧ diagonal n x ≤ quad n x := by
  classical
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      le_mul_of_one_le_left (sq_nonneg _) (Q_diag_ge_one n i)
  · unfold diagonal quad
    apply Finset.sum_le_sum
    intro i _
    rw [pow_two, ← mul_assoc]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (mul_nonneg (Q_nonneg n i j) (hx i)) (hx j))
      (Finset.mem_univ i)

private theorem quad_nonneg (n : ℕ) (x : Point n) (hx : x ∈ orthant n) :
    0 ≤ quad n x :=
  le_trans (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))
    ((diag_bounds n x hx).1.trans (diag_bounds n x hx).2)

private theorem energy_integrable (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (energy n t) (μ n) := by
  have hG : Integrable (fun x : Point n => ∏ i, Real.exp (-t * x i ^ 2)) volume :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq ht)
  apply hG.restrict.mono' (regular_energy n t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n))) (orthant_measurable n)] with x hx
  unfold energy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left ((diag_bounds n x hx).1.trans (diag_bounds n x hx).2)
    (neg_nonpos.mpr ht.le)

private theorem quad_smul (n : ℕ) (r : ℝ) (x : Point n) :
    quad n (r • x) = r^2 * quad n x := by
  unfold quad
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem dens_eq (n : ℕ) (x : Point n) : dens n x = energy n (1 / 2) x := by
  unfold dens energy
  congr 1
  ring

private noncomputable def mass (n : ℕ) : ℝ := ∫ x, energy n (1/2) x ∂μ n

private theorem positive_orthant (n : ℕ) : 0 < volume (orthant n) := by
  apply Measure.measure_pos_of_nonempty_interior
  let U : Set (Point n) := ⋂ i : Fin n, {x | 0 < x i}
  have hu : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)
  have hs : U ⊆ orthant n := by
    intro x hx i
    exact le_of_lt ((Set.mem_iInter.mp hx) i)
  refine ⟨fun _ => 1, interior_maximal hs hu ?_⟩
  apply Set.mem_iInter.mpr
  intro i
  norm_num

private theorem mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  rw [integral_pos_iff_support_of_nonneg (f := energy n (1/2)) (fun _ => (Real.exp_pos _).le)
    (energy_integrable n (by norm_num))]
  rw [show Function.support (energy n (1 / 2)) = Set.univ by
    ext x; simp [Function.mem_support, energy, Real.exp_ne_zero]]
  rw [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact positive_orthant n

private theorem quad_integrable (n : ℕ) :
    Integrable (fun x => quad n x * energy n (1/2) x) (μ n) := by
  have he := (energy_integrable n (by norm_num : (0 : ℝ) < 1/4)).const_mul 4
  refine he.mono' ((regular_quad n).mul (regular_energy n (1/2))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n))) (orthant_measurable n)] with x hx
  have hqx := quad_nonneg n x hx
  unfold energy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hqx (Real.exp_pos _).le)]
  have heq : -(1 / 2 : ℝ) * quad n x = -(1 / 4 : ℝ) * quad n x - quad n x / 4 := by ring
  rw [heq, Real.exp_sub, ← mul_div_assoc]
  have hh := Real.add_one_le_exp (quad n x / 4)
  have hz : 0 < Real.exp (quad n x / 4) := Real.exp_pos _
  apply (div_le_iff₀ hz).2
  have hl : quad n x ≤ 4 * Real.exp (quad n x / 4) := by linarith
  calc
    quad n x * Real.exp (-(1 / 4 : ℝ) * quad n x) ≤
        (4 * Real.exp (quad n x / 4)) * Real.exp (-(1 / 4 : ℝ) * quad n x) :=
      mul_le_mul_of_nonneg_right hl (Real.exp_nonneg _)
    _ = _ := by ring

private theorem energy_dilate (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ x, energy n (r^2/2) x ∂μ n) = (r^n)⁻¹ * mass n := by
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point n))
    ((orthant n).indicator (energy n (1/2))) r (hR := hr.le)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul,
    integral_indicator (orthant_measurable n)] at he
  unfold mass μ
  rw [← he, ← integral_indicator (orthant_measurable n)]
  apply integral_congr_ae
  filter_upwards with x
  have hx : r • x ∈ orthant n ↔ x ∈ orthant n := by
    change (∀ i, 0 ≤ r * x i) ↔ ∀ i, 0 ≤ x i
    simp [mul_nonneg_iff_of_pos_left hr]
  by_cases h : x ∈ orthant n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hx.mpr h), energy, energy, quad_smul]
    congr 1
    ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hs => h (hx.mp hs))]

private noncomputable def quadMass (n : ℕ) : ℝ :=
  ∫ x, quad n x * energy n (1/2) x ∂μ n

private theorem quad_integral_le (n : ℕ) :
    quadMass n ≤ (n : ℝ) * mass n := by
  have hbefore (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) :
      mass n + ((1-r^2)/2) * quadMass n ≤ (r^n)⁻¹ * mass n := by
    rw [← energy_dilate n r h₀]
    unfold mass quadMass
    rw [← integral_const_mul, ← integral_add (energy_integrable n (by norm_num))
      ((quad_integrable n).const_mul _)]
    apply integral_mono
      ((energy_integrable n (by norm_num)).add ((quad_integrable n).const_mul _))
      (energy_integrable n (by positivity))
    intro x
    have he := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (((1-r^2)/2) * quad n x))
      (show 0 ≤ energy n (1/2) x from (Real.exp_pos _).le)
    rw [energy, ← Real.exp_add] at he
    convert he using 1
    · simp only [Pi.add_apply, energy]
      ring
    · unfold energy
      congr 1
      ring
  have hpoly (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) :
      (1+r) * r^n * quadMass n ≤ 2 * mass n * ∑ i ∈ Finset.range n, r^i := by
    have hp := pow_pos h₀ n
    have hh := mul_le_mul_of_nonneg_left (hbefore r h₀ h₁) hp.le
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hh
    have hg := geom_sum_mul_neg r n
    have hm := congrArg (fun y : ℝ => 2 * mass n * y) hg
    apply le_of_mul_le_mul_left (a := 1-r) _ (by linarith)
    linear_combination 2 * hh - hm
  let G := fun r : ℝ => 2 * mass n * (∑ i ∈ Finset.range n, r^i) -
    (1+r)*r^n*quadMass n
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hG : 0 ≤ G 1 := by
    apply ge_of_tendsto (hGc.continuousWithinAt : Tendsto G (𝓝[<] 1) (𝓝 (G 1)))
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr
    exact sub_nonneg.mpr (hpoly r hr.1 hr.2)
  have he : G 1 = 2 * ((n : ℝ) * mass n - quadMass n) := by
    dsimp [G]
    simp
    ring
  rw [he] at hG
  linarith


private noncomputable def E (n : ℕ) (f : Point n → ℝ) : ℝ :=
  (∫ x, f x * energy n (1/2) x ∂μ n) / mass n

private def HasMoment (n : ℕ) (f : Point n → ℝ) : Prop :=
  Integrable (fun x => f x * energy n (1/2) x) (μ n)

private theorem hm_of_le {n : ℕ} {f : Point n → ℝ} (hf : Continuous f)
    {a b : ℝ} (hb : ∀ x ∈ orthant n, 0 ≤ f x ∧ f x ≤ a + b * quad n x) :
    HasMoment n f := by
  have h := ((energy_integrable n (by norm_num : (0:ℝ) < 1/2)).const_mul a).add
    ((quad_integrable n).const_mul b)
  refine h.mono' (hf.mul (regular_energy n (1/2))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n))) (orthant_measurable n)]
    with x hx
  have he : 0 ≤ energy n (1/2) x := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb x hx).1 he)]
  simpa only [Pi.add_apply, add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hb x hx).2 he

private theorem e_le {n : ℕ} {f g : Point n → ℝ}
    (hf : HasMoment n f) (hg : HasMoment n g)
    (hle : ∀ x ∈ orthant n, f x ≤ g x) : E n f ≤ E n g := by
  apply div_le_div_of_nonneg_right _ (mass_pos n).le
  apply integral_mono_ae hf hg
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n))) (orthant_measurable n)]
    with x hx
  exact mul_le_mul_of_nonneg_right (hle x hx) (Real.exp_pos _).le

private theorem hm_const (n : ℕ) (a : ℝ) : HasMoment n (fun _ => a) :=
  (energy_integrable n (by norm_num : (0:ℝ) < 1/2)).const_mul a

private theorem hm_add {n : ℕ} {f g : Point n → ℝ}
    (hf : HasMoment n f) (hg : HasMoment n g) : HasMoment n (fun x => f x + g x) := by
  unfold HasMoment
  simp only [add_mul]
  exact hf.add hg

private theorem hm_mul {n : ℕ} {f : Point n → ℝ} (hf : HasMoment n f) (a : ℝ) :
    HasMoment n (fun x => a * f x) := by
  simpa only [HasMoment, mul_assoc] using hf.const_mul a

private theorem e_const (n : ℕ) (a : ℝ) : E n (fun _ => a) = a := by
  unfold E
  rw [integral_const_mul]
  exact mul_div_cancel_right₀ a (mass_pos n).ne'

private theorem e_add {n : ℕ} {f g : Point n → ℝ}
    (hf : HasMoment n f) (hg : HasMoment n g) :
    E n (fun x => f x + g x) = E n f + E n g := by
  unfold E
  simp only [add_mul]
  rw [integral_add hf hg, add_div]

private theorem e_mul {n : ℕ} (f : Point n → ℝ) (a : ℝ) :
    E n (fun x => a * f x) = a * E n f := by
  unfold E
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]

private theorem hm_sum {ι : Type} {n : ℕ} (s : Finset ι) (f : ι → Point n → ℝ)
    (hf : ∀ i ∈ s, HasMoment n (f i)) : HasMoment n (fun x => ∑ i ∈ s, f i x) := by
  unfold HasMoment at *
  simp only [Finset.sum_mul]
  exact integrable_finsetSum s hf

private theorem e_sum {ι : Type} {n : ℕ} (s : Finset ι) (f : ι → Point n → ℝ)
    (hf : ∀ i ∈ s, HasMoment n (f i)) :
    E n (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E n (f i) := by
  unfold E
  simp only [Finset.sum_mul]
  rw [integral_finsetSum s hf, Finset.sum_div]

private theorem hm_square {n : ℕ} (i : Fin n) : HasMoment n (fun x => x i ^ 2) := by
  apply hm_of_le (by fun_prop) (a := 0) (b := 1)
  intro x hx
  refine ⟨sq_nonneg _, ?_⟩
  simp only [one_mul, zero_add]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans
    ((diag_bounds n x hx).1.trans (diag_bounds n x hx).2)

private theorem hm_coord {n : ℕ} (i : Fin n) : HasMoment n (fun x => x i) := by
  apply hm_of_le (by fun_prop) (a := 1) (b := 1)
  intro x hx
  have hi := (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans
    ((diag_bounds n x hx).1.trans (diag_bounds n x hx).2)
  exact ⟨hx i, by nlinarith [sq_nonneg (x i - 1)]⟩

private theorem hm_product {n : ℕ} (i j : Fin n) : HasMoment n (fun x => x i * x j) := by
  apply hm_of_le (by fun_prop) (a := 0) (b := 1)
  intro x hx
  let h (i : Fin n) := (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i)).trans ((diag_bounds n x hx).1.trans (diag_bounds n x hx).2)
  exact ⟨mul_nonneg (hx i) (hx j), by nlinarith [h i, h j, sq_nonneg (x i - x j)]⟩

private theorem e_quad_le (n : ℕ) : E n (quad n) ≤ n :=
  (div_le_iff₀ (mass_pos n)).2 (quad_integral_le n)

private theorem e_diagonal_eq (n : ℕ) : E n (diagonal n) = condMoment n := by
  unfold E condMoment diagonal mass μ
  simp_rw [dens_eq]

private noncomputable def row (n : ℕ) (i : Fin n) (x : Point n) : ℝ :=
  ∑ j, Q n i j * x j

private theorem row_nonneg (n : ℕ) (i : Fin n) (x : Point n) (hx : x ∈ orthant n) :
    0 ≤ row n i x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Q_nonneg n i j) (hx j)

private theorem row_cont (n : ℕ) (i : Fin n) : Continuous (row n i) := by
  unfold row
  fun_prop

private theorem hm_row (n : ℕ) (i : Fin n) : HasMoment n (row n i) :=
  hm_sum Finset.univ _ (fun j _ => hm_mul (hm_coord j) (Q n i j))

private theorem Q_symm (n : ℕ) (i j : Fin n) : Q n i j = Q n j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [Q, h, Ne.symm h, Nat.add_comm i.val j.val]

private theorem Q_diag_le (n : ℕ) (i : Fin n) : Q n i i ≤ (n : ℝ) := by
  rw [Q_diagonal]
  exact sub_le_self _ (Nat.cast_nonneg _)

private theorem Q_off_le (n : ℕ) (i j : Fin n) (h : i ≠ j) : Q n i j ≤ 1 := by
  unfold Q
  rw [if_neg h]
  split <;> norm_num

private noncomputable def bil (n : ℕ) (x y : Point n) : ℝ :=
  ∑ i, x i * row n i y

private theorem bil_self (n : ℕ) (x : Point n) : bil n x x = quad n x := by
  unfold bil row quad
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem bil_right_add (n : ℕ) (x y z : Point n) :
    bil n x (y + z) = bil n x y + bil n x z := by
  simp only [bil, row, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem bil_symm (n : ℕ) (x y : Point n) : bil n x y = bil n y x := by
  simp only [bil, row, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Q_symm n i j]
  ring

private theorem quad_add (n : ℕ) (x y : Point n) :
    quad n (x+y) = quad n x + 2 * bil n y x + quad n y := by
  rw [← bil_self, bil_right_add, bil_symm n (x+y) x, bil_symm n (x+y) y,
    bil_right_add, bil_right_add, bil_self, bil_self, bil_symm n x y]
  ring

private def pairShift {n : ℕ} (i j : Fin n) (r : ℝ) : Point n :=
  fun k => if k = i then r else if k = j then r else 0

private theorem shift_nonneg {n : ℕ} (i j : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    pairShift i j r ∈ orthant n := by
  intro k
  unfold pairShift
  split <;> first | exact hr | split <;> positivity

private theorem bil_shift {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : ℝ) (x : Point n) :
    bil n (pairShift i j r) x = r * (row n i x + row n j x) := by
  unfold bil pairShift
  have h (k : Fin n) :
      (if k = i then r else if k = j then r else 0) * row n k x =
      (if k = i then r * row n k x else 0) + (if k = j then r * row n k x else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j <;> simp [hi, hj, hij.symm]
  simp_rw [h]
  simp [Finset.sum_add_distrib, mul_add]

private theorem row_shift {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : ℝ) (k : Fin n) :
    row n k (pairShift i j r) = r * (Q n k i + Q n k j) := by
  unfold row pairShift
  have h (l : Fin n) :
      Q n k l * (if l = i then r else if l = j then r else 0) =
      (if l = i then r * Q n k l else 0) + (if l = j then r * Q n k l else 0) := by
    by_cases hi : l = i
    · subst l
      simp [hij, mul_comm]
    · by_cases hj : l = j <;> simp [hi, hj, hij.symm, mul_comm]
  simp_rw [h]
  simp [Finset.sum_add_distrib, mul_add]

private theorem shift_quad_le {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : ℝ) :
    quad n (pairShift i j r) ≤ 2 * (r^2 * ((n : ℝ) + 1)) := by
  rw [← bil_self, bil_shift _ _ hij, row_shift _ _ hij, row_shift _ _ hij]
  have h : Q n i i + Q n i j + (Q n j i + Q n j j) ≤ 2 * ((n : ℝ)+1) := by
    linarith [Q_diag_le n i, Q_diag_le n j, Q_off_le n i j hij, Q_off_le n j i hij.symm]
  calc
    r * (r * (Q n i i + Q n i j) + r * (Q n j i + Q n j j)) =
        r^2 * (Q n i i + Q n i j + (Q n j i + Q n j j)) := by ring
    _ ≤ r^2 * (2 * ((n : ℝ)+1)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

private theorem shifted_mass (n : ℕ) (v : Point n) :
    (∫ x in Set.Ici v, energy n (1/2) x) = ∫ x, energy n (1/2) (x+v) ∂μ n := by
  have h := (measurePreserving_add_right (volume : Measure (Point n)) v).setIntegral_preimage_emb
    (MeasurableEquiv.addRight v).measurableEmbedding (energy n (1/2)) (Set.Ici v)
  have hs : (fun x : Point n => x+v) ⁻¹' Set.Ici v = orthant n := by
    ext x
    change (∀ k, v k ≤ x k + v k) ↔ ∀ k, 0 ≤ x k
    simp
  rw [hs] at h
  exact h.symm

private theorem pair_shift_lower {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (r : ℝ) (hr : 0 ≤ r) (c : ℝ) :
    r^2 * Real.exp (-c) *
      (1+c-(r * (E n (row n i) + E n (row n j)) + quad n (pairShift i j r)/2)) ≤
      E n (fun x => x i * x j) := by
  classical
  let v := pairShift i j r
  let cost := fun x : Point n => r * (row n i x + row n j x) + quad n v/2
  let weight := fun x : Point n => Real.exp (-cost x)
  have hv : v ∈ orthant n := shift_nonneg i j hr
  have hcost : HasMoment n cost :=
    hm_add (hm_mul (hm_add (hm_row n i) (hm_row n j)) r) (hm_const n _)
  have hweight : HasMoment n weight := by
    have hc : Continuous cost :=
      (continuous_const.mul ((row_cont n i).add (row_cont n j))).add continuous_const
    apply hm_of_le hc.neg.rexp (a := 1) (b := 0)
    intro x hx
    have hpos : 0 ≤ cost x := by
      exact add_nonneg (mul_nonneg hr (add_nonneg (row_nonneg n i x hx) (row_nonneg n j x hx)))
        (div_nonneg (quad_nonneg n v hv) (by norm_num))
    refine ⟨Real.exp_nonneg _, ?_⟩
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hpos)
  have hInt : E n weight = (∫ x in Set.Ici v, energy n (1/2) x) / mass n := by
    unfold E
    rw [shifted_mass n v]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp (-cost x) * energy n (1/2) x = energy n (1/2) (x+v)
    unfold energy
    rw [← Real.exp_add, quad_add, bil_shift _ _ hij]
    congr 1
    unfold cost
    ring
  have hp : r^2 * E n weight ≤ E n (fun x => x i * x j) := by
    rw [hInt, ← mul_div_assoc]
    unfold E
    apply div_le_div_of_nonneg_right _ (mass_pos n).le
    rw [← integral_const_mul]
    have hm : MeasurableSet (Set.Ici v) := isClosed_Ici.measurableSet
    have hsub : Set.Ici v ⊆ orthant n := fun _ hx k => (hv k).trans (hx k)
    calc
      (∫ x in Set.Ici v, r^2 * energy n (1/2) x) ≤
          ∫ x in Set.Ici v, (x i * x j) * energy n (1/2) x := by
        apply integral_mono_ae
          (((energy_integrable n (by norm_num : (0:ℝ) < 1/2)).const_mul (r^2)).mono_measure
            (Measure.restrict_mono hsub le_rfl))
          ((hm_product i j).mono_measure (Measure.restrict_mono hsub le_rfl))
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n))) hm] with x hx
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hi : r ≤ x i := by simpa [v, pairShift] using hx i
        have hj : r ≤ x j := by simpa [v, pairShift, hij.symm] using hx j
        exact (pow_two r).symm ▸ mul_le_mul hi hj hr (hr.trans hi)
      _ ≤ _ := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (by
          filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n)))
            (orthant_measurable n)] with x hx
          exact mul_nonneg (mul_nonneg (hx i) (hx j)) (Real.exp_nonneg _))
        (hm_product i j)
  have ht (x : Point n) : Real.exp (-c) * ((1+c) - cost x) ≤ weight x := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c-cost x)) (Real.exp_nonneg (-c))
    rw [← Real.exp_add] at h
    simpa only [weight, show -c + (c - cost x) = -cost x by ring,
      show c - cost x + 1 = 1+c-cost x by ring] using h
  have he := e_le (hm_mul (hm_add (hm_const n (1+c)) (hm_mul hcost (-1))) (Real.exp (-c)))
    hweight (fun x _ => by simpa [sub_eq_add_neg] using ht x)
  rw [e_mul, e_add (hm_const n _) (hm_mul hcost _), e_const, e_mul] at he
  have hE : E n cost = r * (E n (row n i) + E n (row n j)) + quad n v/2 := by
    unfold cost
    rw [e_add (hm_mul (hm_add (hm_row n i) (hm_row n j)) r) (hm_const n _),
      e_mul, e_add (hm_row n i) (hm_row n j), e_const]
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg r)
  rw [hE] at hh
  let a := r * (E n (row n i) + E n (row n j)) + quad n (pairShift i j r)/2
  change r^2 * (Real.exp (-c) * ((1+c) + -1 * a)) ≤ r^2 * E n weight at hh
  change r^2 * Real.exp (-c) * (1+c-a) ≤ E n (fun x => x i * x j)
  calc
    _ = r^2 * (Real.exp (-c) * ((1+c) + -1 * a)) := by ring
    _ ≤ _ := hh.trans hp

/-- Restricting the diagonal sum to coordinates of weight at least d bounds their squares. -/
private theorem weighted_squares_le {n : ℕ} (s : Finset (Fin n)) {d : ℝ}
    (hd : ∀ i ∈ s, d ≤ Q n i i) (x : Point n) (hx : x ∈ orthant n) :
    d * (∑ i ∈ s, x i ^ 2) ≤ quad n x := by
  rw [Finset.mul_sum]
  calc
    (∑ i ∈ s, d * x i ^ 2) ≤ ∑ i ∈ s, Q n i i * x i ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)
    _ ≤ diagonal n x := by
      unfold diagonal
      exact Finset.sum_le_sum_of_subset_of_nonneg s.subset_univ
        (fun i _ _ => mul_nonneg (Q_nonneg n i i) (sq_nonneg _))
    _ ≤ _ := (diag_bounds n x hx).2

private theorem linear_moment_bound {n : ℕ} (s : Finset (Fin n)) {d r : ℝ}
    (hd : 0 < d) (hQ : ∀ i ∈ s, d ≤ Q n i i) :
    2*r*(∑ i ∈ s, E n (fun x => x i)) ≤ (n : ℝ)/d + (s.card : ℝ)*r^2 := by
  have he (x : Point n) (hx : x ∈ orthant n) :
      2*r*(∑ i ∈ s, x i) ≤ quad n x / d + (s.card : ℝ)*r^2 := by
    have hlin := Finset.sum_le_sum (s := s)
      (f := fun i => 2*r*x i) (g := fun i => x i^2+r^2)
      (fun i _ => by nlinarith [sq_nonneg (x i - r)])
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hlin
    have hs : (∑ i ∈ s, x i ^ 2) ≤ quad n x / d := by
      apply (le_div_iff₀ hd).2
      rw [mul_comm]
      exact weighted_squares_le s hQ x hx
    linarith
  have hh := e_le
    (hm_mul (hm_sum s _ (fun i _ => hm_coord i)) (2*r))
    (hm_add (hm_mul (quad_integrable n) d⁻¹) (hm_const n ((s.card : ℝ)*r^2)))
    (fun x hx => by simpa only [div_eq_inv_mul] using he x hx)
  rw [e_mul, e_sum s _ (fun i _ => hm_coord i),
    e_add (hm_mul (quad_integrable n) d⁻¹) (hm_const n _), e_mul, e_const] at hh
  have hq := mul_le_mul_of_nonneg_left (e_quad_le n) (inv_nonneg.mpr hd.le)
  rw [div_eq_inv_mul]
  linarith

private def supportBlock (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val + m < n)

private theorem row_le {n m : ℕ} (i : Fin n) (hi : m ≤ i.val) (x : Point n)
    (hx : x ∈ orthant n) :
    row n i x ≤ n * x i + ∑ k ∈ supportBlock n m, x k := by
  classical
  unfold row supportBlock
  have h (j : Fin n) :
      Q n i j * x j ≤ (if j = i then n * x j else 0) +
        (if j.val + m < n then x j else 0) := by
    by_cases hj : j = i
    · subst j
      have hpos : 0 ≤ (if i.val + m < n then x i else 0) := by
        split <;> first | exact hx i | positivity
      simpa using (mul_le_mul_of_nonneg_right (Q_diag_le n i) (hx i)).trans
        (le_add_of_nonneg_right hpos)
    · have hij := Ne.symm hj
      by_cases hq : i.val + j.val + 1 ≤ n
      · have hb : j.val + m < n := by omega
        simp [Q, hj, hij, hq, hb]
      · simp only [Q, if_neg hij, if_neg hq, zero_mul, if_neg hj, zero_add]
        split <;> first | exact hx j | positivity
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => h j)
  simpa [Finset.sum_add_distrib, Finset.sum_filter] using he

private theorem e_row_le {n m : ℕ} (i : Fin n) (hi : m ≤ i.val) :
    E n (row n i) ≤ n * E n (fun x => x i) +
      ∑ k ∈ supportBlock n m, E n (fun x => x k) := by
  have h := e_le (hm_row n i)
    (hm_add (hm_mul (hm_coord i) (n : ℝ))
      (hm_sum (supportBlock n m) _ (fun k _ => hm_coord k))) (row_le i hi)
  rw [e_add (hm_mul (hm_coord i) (n : ℝ)) (hm_sum (supportBlock n m) _ (fun k _ => hm_coord k)),
    e_mul, e_sum (supportBlock n m) _ (fun k _ => hm_coord k)] at h
  exact h

private theorem diagonal_plus_cross_le {n : ℕ} (s t : Finset (Fin n)) (hdis : Disjoint s t)
    (hQ : ∀ i ∈ s, ∀ j ∈ t, Q n i j = 1) (x : Point n) (hx : x ∈ orthant n) :
    diagonal n x + (∑ i ∈ s, ∑ j ∈ t, x i * x j) ≤ quad n x := by
  classical
  unfold diagonal quad
  have hs : (∑ i ∈ s, ∑ j ∈ t, x i * x j) =
      ∑ i, if i ∈ s then ∑ j ∈ t, x i * x j else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ s
  · rw [if_pos hi, pow_two, ← mul_assoc]
    have hit : i ∉ t := (Finset.disjoint_left.mp hdis) hi
    have hrewrite : (∑ j ∈ t, x i * x j) = ∑ j ∈ t, Q n i j * x i * x j := by
      exact Finset.sum_congr rfl (fun j hj => by rw [hQ i hi j hj, one_mul])
    rw [hrewrite, ← Finset.sum_insert (f := fun j : Fin n => Q n i j * x i * x j) hit]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => mul_nonneg (mul_nonneg (Q_nonneg n i j) (hx i)) (hx j))
  · rw [if_neg hi, add_zero, pow_two, ← mul_assoc]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (Q_nonneg n i j) (hx i)) (hx j))
      (Finset.mem_univ i)

private theorem e_diagonal_add_cross_le {n : ℕ} (s t : Finset (Fin n)) (hdis : Disjoint s t)
    (hQ : ∀ i ∈ s, ∀ j ∈ t, Q n i j = 1) :
    condMoment n + (∑ i ∈ s, ∑ j ∈ t, E n (fun x => x i * x j)) ≤ n := by
  have hd : HasMoment n (diagonal n) :=
    hm_sum Finset.univ _ (fun i _ => hm_mul (hm_square i) (Q n i i))
  have hc : HasMoment n (fun x => ∑ i ∈ s, ∑ j ∈ t, x i * x j) :=
    hm_sum s _ (fun i _ => hm_sum t _ (fun j _ => hm_product i j))
  have he := (e_le (hm_add hd hc) (quad_integrable n) (diagonal_plus_cross_le s t hdis hQ)).trans
    (e_quad_le n)
  rw [e_add hd hc, e_diagonal_eq, e_sum s _ (fun i _ => hm_sum t _ (fun j _ => hm_product i j))] at he
  simp_rw [e_sum t _ (fun j _ => hm_product _ j)] at he
  exact he

private def block {n : ℕ} (a m : ℕ) (h : a + m ≤ n) : Finset (Fin n) :=
  Finset.univ.map ⟨fun i : Fin m => ⟨a + i.val, by have := i.isLt; omega⟩,
    fun i j hij => Fin.ext (by have := congrArg Fin.val hij; simp at this; omega)⟩

private theorem block_card {n a m : ℕ} (h : a + m ≤ n) : (block a m h).card = m := by
  simp [block]

private theorem mem_block_bounds {n a m : ℕ} {h : a+m ≤ n} {i : Fin n}
    (hi : i ∈ block a m h) : a ≤ i.val ∧ i.val < a+m := by
  obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hi
  rw [← hj]
  change a ≤ a+j.val ∧ a+j.val < a+m
  have := j.isLt
  omega

private theorem bounded_group_rows {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m)
    (hm : 0 < m) (hmn : n ≤ 16*m) (hn : 0 < n)
    {r : ℝ} (hr : 0 ≤ r) (hr2 : r^2 * (n : ℝ) = 1)
    (hi : ∀ i ∈ s, m ≤ i.val ∧ 2*i.val ≤ n) :
    r * (∑ i ∈ s, E n (row n i)) ≤ 26 * (m : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnmR : (n : ℝ) ≤ 16*m := by exact_mod_cast hmn
  let U := supportBlock n m
  let Umean := ∑ k ∈ U, E n (fun x => x k)
  have hUcard : U.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  have hU := linear_moment_bound U (r := r) hmR (by
    intro i hmem
    have hNat : i.val + m < n := (Finset.mem_filter.mp hmem).2
    rw [Q_diagonal]
    have hCast : (i.val : ℝ) + m ≤ n := by exact_mod_cast hNat.le
    linarith)
  change 2*r*Umean ≤ (n : ℝ)/(m : ℝ) + (U.card : ℝ)*r^2 at hU
  have hUdiv : (n : ℝ)/(m : ℝ) ≤ 16 := (div_le_iff₀ hmR).2 hnmR
  have hUprod : (U.card : ℝ)*r^2 ≤ 1 := by
    calc
      (U.card : ℝ)*r^2 ≤ (n : ℝ)*r^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hUcard) (sq_nonneg r)
      _ = 1 := by rw [mul_comm, hr2]
  have hUmean : r * Umean ≤ 9 := by linarith
  let Smean := ∑ i ∈ s, E n (fun x => x i)
  have hS := linear_moment_bound s (r := r) (d := (n : ℝ)/2) (by positivity) (by
    intro i hmem
    rw [Q_diagonal]
    have hCast : (2 : ℝ)*i.val ≤ n := by exact_mod_cast (hi i hmem).2
    linarith)
  change 2*r*Smean ≤ (n : ℝ)/((n : ℝ)/2) + (s.card : ℝ)*r^2 at hS
  have hndiv : (n : ℝ)/((n : ℝ)/2) = 2 := by field_simp
  rw [hs, hndiv] at hS
  have hSscaled := mul_le_mul_of_nonneg_left hS hnR.le
  have hSsimple : r*((n : ℝ)*Smean) ≤ (n : ℝ) + m/2 := by
    have heq : (n : ℝ) * (2 + (m : ℝ) * r^2) = 2*(n : ℝ) + (m : ℝ) := by
      calc
        _ = 2*(n : ℝ) + (m : ℝ) * (r^2 * (n : ℝ)) := by ring
        _ = _ := by rw [hr2, mul_one]
    rw [heq] at hSscaled
    nlinarith only [hSscaled]
  have hrows := Finset.sum_le_sum (s := s) (fun i hiS => e_row_le i (hi i hiS).1)
  change (∑ i ∈ s, E n (row n i)) ≤
    ∑ i ∈ s, ((n : ℝ)*E n (fun x => x i) + Umean) at hrows
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hs] at hrows
  have hrows' := mul_le_mul_of_nonneg_left hrows hr
  have hUscaled := mul_le_mul_of_nonneg_left hUmean hmR.le
  change (∑ i ∈ s, E n (row n i)) ≤ (n : ℝ)*Smean + (m : ℝ)*Umean at hrows
  nlinarith only [hrows', hSsimple, hUscaled, hnmR, hmR]

private theorem large_dimension (n : ℕ) (hn : 16 ≤ n) :
    condMoment n ≤ (1 - Real.exp (-64)/256) * (n : ℝ) := by
  let m := n/8
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : n ≤ 16*m := by dsimp [m]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let r := (Real.sqrt (n : ℝ))⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr2 : r^2 * (n : ℝ) = 1 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hnR.le, inv_mul_cancel₀ hnR.ne']
  let s := block (n := n) m m (by dsimp [m]; omega)
  let t := block (n := n) (2*m) m (by dsimp [m]; omega)
  have hs : s.card = m := block_card _
  have ht : t.card = m := block_card _
  have hsI (i : Fin n) (hi : i ∈ s) : m ≤ i.val ∧ i.val < 2*m := by
    have h := mem_block_bounds hi
    omega
  have htI (i : Fin n) (hi : i ∈ t) : 2*m ≤ i.val ∧ i.val < 3*m := by
    have h := mem_block_bounds hi
    omega
  have hdis : Disjoint s t := Finset.disjoint_left.mpr (fun i hi hj => by
    have h1 := (hsI i hi).2
    have h2 := (htI i hj).1
    omega)
  have hQ (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ t) : Q n i j = 1 := by
    have h1 := (hsI i hi).2
    have h2 := (htI j hj).1
    have h3 := (htI j hj).2
    have hne : i ≠ j := fun he => by rw [he] at h1; omega
    have hjt : i.val + j.val + 1 ≤ n := by dsimp [m] at *; omega
    simp [Q, hne, hjt]
  have hrowS := bounded_group_rows s hs hm hmn (by omega) hr hr2 (fun i hi => by
    have h := hsI i hi
    dsimp [m] at *
    omega)
  have hrowT := bounded_group_rows t ht hm hmn (by omega) hr hr2 (fun i hi => by
    have h := htI i hi
    dsimp [m] at *
    omega)
  let b := r^2 * Real.exp (-64)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hrSmall : r^2 ≤ 1 := by
    have hNp : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      r^2 = r^2 * 1 := by ring
      _ ≤ r^2 * n := mul_le_mul_of_nonneg_left hNp (sq_nonneg r)
      _ = 1 := hr2
  have hPair (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ t) :
      b * (63 - r * (E n (row n i) + E n (row n j))) ≤ E n (fun x => x i*x j) := by
    have hne : i ≠ j := fun he => (Finset.disjoint_left.mp hdis) hi (he ▸ hj)
    have hshift := shift_quad_le i j hne r
    have hexpand : r^2 * ((n : ℝ)+1) = r^2*(n : ℝ) + r^2 := by ring
    have hshift' : quad n (pairShift i j r) / 2 ≤ 2 := by
      rw [hexpand, hr2] at hshift
      linarith only [hshift, hrSmall]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hshift']) hb).trans
      (pair_shift_lower i j hne r hr 64)
  have hpairs := Finset.sum_le_sum (s := s) (fun i hi =>
    Finset.sum_le_sum (s := t) (fun j hj => hPair i hi j hj))
  have hsumConst :
      (∑ i ∈ s, ∑ j ∈ t, b * (63 - r * (E n (row n i) + E n (row n j)))) =
      b * ((63:ℝ)*m^2 - r*m*((∑ i ∈ s, E n (row n i)) + ∑ j ∈ t, E n (row n j))) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hs, ht]
    ring
  rw [hsumConst] at hpairs
  have hcost := mul_le_mul_of_nonneg_left (add_le_add hrowS hrowT) hmR.le
  have hbase : b * (m : ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ t, E n (fun x => x i*x j) := by
    apply le_trans (mul_le_mul_of_nonneg_left _ hb) hpairs
    nlinarith only [hcost, sq_nonneg (m : ℝ)]
  have hRat : (n : ℝ) / 256 ≤ r^2 * (m : ℝ)^2 := by
    have hmnR : (n : ℝ) ≤ 16*m := by exact_mod_cast hmn
    have h16 : (n : ℝ) ^ 2 ≤ (16 * (m : ℝ)) ^ 2 := by
      gcongr
    have hSq := mul_le_mul_of_nonneg_left h16 (sq_nonneg r)
    nlinarith only [hSq, congrArg (fun x : ℝ => n*x) hr2]
  have hgap : (n : ℝ) * (Real.exp (-64)/256) ≤ b * (m : ℝ)^2 := by
    calc
      (n : ℝ) * (Real.exp (-64)/256) = Real.exp (-64) * ((n : ℝ)/256) := by ring
      _ ≤ Real.exp (-64) * (r^2 * (m : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hRat (Real.exp_nonneg _)
      _ = _ := by dsimp [b]; ring
  have hh := e_diagonal_add_cross_le s t hdis hQ
  linarith [hgap.trans hbase]

private theorem dimension_strict (n : ℕ) (hn : 2 ≤ n) : condMoment n < n := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    contradiction
  let c := 1 * (E n (row n i) + E n (row n j)) + quad n (pairShift i j 1)/2
  have hp := pair_shift_lower i j hne 1 (by norm_num) c
  have hpos : 0 < E n (fun x => x i * x j) := by
    apply lt_of_lt_of_le _ hp
    have h : 1 + c - (1 * (E n (row n i) + E n (row n j)) +
      quad n (pairShift i j 1) / 2) = 1 := by change 1+c-c=1; ring
    rw [h]
    positivity
  have hQ : Q n i j = 1 := by
    have hh : i.val + j.val + 1 ≤ n := by simpa [i, j] using hn
    simp [Q, hne, hh]
  have hle := e_diagonal_add_cross_le {i} {j} (by simpa using hne)
    (fun a ha b hb => by simpa [(Finset.mem_singleton.mp ha), (Finset.mem_singleton.mp hb)] using hQ)
  simp only [Finset.sum_singleton] at hle
  linarith

private theorem full_bound : ∃ ε : ℝ, ε < 1 ∧ ∀ n : ℕ, 2 ≤ n → condMoment n ≤ ε * (n : ℝ) := by
  classical
  let s := Finset.Icc (2 : ℕ) 15
  have hs : s.Nonempty := ⟨2, by decide⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s (fun n => condMoment n / (n : ℝ)) hs
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  let e₀ := 1 - Real.exp (-64)/256
  let e₁ := condMoment k / (k : ℝ)
  have he₀ : e₀ < 1 := by dsimp [e₀]; linarith [show 0 < Real.exp (-64)/256 by positivity]
  have he₁ : e₁ < 1 := (div_lt_iff₀ (by exact_mod_cast (show 0 < k by omega))).2
    (by simpa using dimension_strict k hk2)
  refine ⟨max e₀ e₁, max_lt he₀ he₁, ?_⟩
  intro n hn
  have h₀ : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  by_cases h : 16 ≤ n
  · exact (large_dimension n h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀.le)
  · have hm : n ∈ s := by dsimp [s]; exact Finset.mem_Icc.mpr ⟨hn, by omega⟩
    have hb := (div_le_iff₀ h₀).1 (hmax n hm)
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀.le)

end TruncatedGaussianBound.Proof

/-- A single constant strictly below one bounds the normalized moment in every dimension n ≥ 2. -/
theorem TruncatedGaussianBound.uniform_bound :
    ∃ ε : ℝ, ε < 1 ∧ ∀ n : ℕ, 2 ≤ n → TruncatedGaussianBound.condMoment n ≤ ε * (n : ℝ) := by
  exact TruncatedGaussianBound.Proof.full_bound
