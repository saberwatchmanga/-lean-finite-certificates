import Mathlib

/-!
# A sharp constant for holomorphic functions on the unit disk

Problem posed by user67184 on MathOverflow (CC BY-SA 4.0).
https://mathoverflow.net/questions/506221
Formalization: @willtucker42

The functions below have domain `ℂ` for convenience. The hypotheses and integrals
use only their restrictions to the open unit disk.
-/

namespace OMA.S_mo_506221

open MeasureTheory

def disk : Set ℂ := Metric.ball 0 1

noncomputable def normalizedAreaIntegral (f : ℂ → ℝ) : ℝ :=
  (∫ z in disk, f z) / Real.pi

noncomputable def ratio (h : ℂ → ℂ) : ℝ :=
  Real.sqrt 2 * normalizedAreaIntegral (fun z ↦ ‖h z‖ * |(h z).re|) /
    normalizedAreaIntegral (fun z ↦ ‖h z‖ ^ 2)

def claim : Prop :=
    sSup {r : ℝ | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h disk ∧ h 0 = 0 ∧
      MemLp h 2 (volume.restrict disk) ∧ (∃ z ∈ disk, h z ≠ 0) ∧ r = ratio h} = 1

end OMA.S_mo_506221


/-!
# A uniform gap in the disk-area ratio

Apply the harmonic conjugation estimate to the square of the holomorphic function.
We prove an explicit area estimate with constant 16 using the differentiated Schwarz
formula, averaging in angle, integration by parts, and exhaustion by smaller disks.
The disk mean of the square vanishes. An integrated square then bounds the ratio by
`1 - 1/4608`.

The harmonic-conjugation approach appears in project notes #531718 (@willtucker42)
and #935963 (@wesleyfei1). See also Paweł Sobolewski, “Properties of harmonic
conjugates,” Theorem HL, https://bc.umcs.pl/Content/22039/PDF/czas4050_62_2008_15.pdf.
-/

open MeasureTheory

namespace BergmanGap

private theorem pointwise (L : ℝ) (hL : 0 ≤ L) (z : ℂ) :
    2 * L * |(z ^ 2).re| ≤ ‖z‖ ^ 2 +
      (3 * L) ^ 2 * ((z ^ 2).re + 2 * ‖z‖ ^ 2 - 2 * Real.sqrt 2 * (‖z‖ * |z.re|)) := by
  have h₁ : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two z, Complex.mul_re]
    ring
  have h₂ : (Real.sqrt 2 * |z.re|) ^ 2 = 2 * z.re ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have h₃ : Real.sqrt 2 * |z.re| + ‖z‖ ≤ 3 * ‖z‖ := by
    have hs : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [mul_le_mul hs (Complex.abs_re_le_norm z) (abs_nonneg z.re) (by norm_num : (0:ℝ) ≤ 2)]
  have h₄ : |(z ^ 2).re| =
      |Real.sqrt 2 * |z.re| - ‖z‖| * (Real.sqrt 2 * |z.re| + ‖z‖) := by
    rw [h₁, ← h₂, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * |z.re| + ‖z‖), mul_comm]
  have h₅ : |Real.sqrt 2 * |z.re| - ‖z‖| ^ 2 =
      (z ^ 2).re + 2 * ‖z‖ ^ 2 - 2 * Real.sqrt 2 * (‖z‖ * |z.re|) := by
    rw [sq_abs, h₁, sub_sq, h₂]
    ring
  rw [← h₅, h₄]
  calc
    _ ≤ 2 * L * (|Real.sqrt 2 * |z.re| - ‖z‖| * (3 * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (‖z‖ - 3 * L * |Real.sqrt 2 * |z.re| - ‖z‖|)]

/-- An area conjugation estimate forces a quantitative gap in the ratio. -/
theorem uniform_gap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℂ} (hh : MemLp h 2 μ) {L : ℝ} (hL : 0 < L)
    (hmean : (∫ x, (h x ^ 2).re ∂μ) = 0)
    (hbound : (∫ x, ‖h x‖ ^ 2 ∂μ) ≤ L * ∫ x, |(h x ^ 2).re| ∂μ)
    (hpos : 0 < ∫ x, ‖h x‖ ^ 2 ∂μ) :
    Real.sqrt 2 * (∫ x, ‖h x‖ * |(h x).re| ∂μ) / (∫ x, ‖h x‖ ^ 2 ∂μ) ≤
      1 - 1 / (18 * L ^ 2) := by
  have hs := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hh₀ := hh.aestronglyMeasurable
  have hre := Complex.continuous_re.comp_aestronglyMeasurable hh₀
  have hsq := Complex.continuous_re.comp_aestronglyMeasurable (hh₀.pow 2)
  have hm : Integrable (fun x => ‖h x‖ * |(h x).re|) μ := by
    apply hs.mono' (hh₀.norm.mul (continuous_abs.comp_aestronglyMeasurable hre))
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖h x‖ * |(h x).re|‖ ≤ ‖h x‖ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖h x‖ * |(h x).re|), pow_two]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (norm_nonneg _)
  have hr : Integrable (fun x => (h x ^ 2).re) μ := by
    apply hs.mono' hsq
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, ← norm_pow]
      exact Complex.abs_re_le_norm _
  have hi : (∫ x, 2 * L * |(h x ^ 2).re| ∂μ) ≤
      ∫ x, ‖h x‖ ^ 2 +
        (3 * L) ^ 2 * ((h x ^ 2).re + 2 * ‖h x‖ ^ 2 -
          2 * Real.sqrt 2 * (‖h x‖ * |(h x).re|)) ∂μ := by
    apply integral_mono ((hr.norm).const_mul _) (hs.add (((hr.add (hs.const_mul _)).sub (hm.const_mul _)).const_mul _))
    exact fun x => pointwise L hL.le (h x)
  rw [integral_const_mul, integral_add hs (by fun_prop), integral_const_mul,
    integral_sub (by fun_prop) (by fun_prop), integral_add hr (hs.const_mul _),
    integral_const_mul, integral_const_mul, hmean, zero_add] at hi
  apply (div_le_iff₀ hpos).2
  have den : (18 * L ^ 2) ≠ 0 := by positivity
  apply (le_of_sub_nonneg)
  have H : 0 ≤ (18 * L ^ 2) * ((1 - 1 / (18 * L ^ 2)) * (∫ x, ‖h x‖ ^ 2 ∂μ) -
      Real.sqrt 2 * (∫ x, ‖h x‖ * |(h x).re| ∂μ)) := by
    field_simp [den]
    nlinarith [hi, hbound]
  exact nonneg_of_mul_nonneg_right H (by positivity)

end BergmanGap

open MeasureTheory Set Metric Filter
open scoped Real Topology

namespace BergmanGap

theorem polar_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (Q : ℝ) :
    (∫ z in ball (0 : ℂ) Q, f z) =
      ∫ p in Ioo (0 : ℝ) Q ×ˢ Ioo (-π) π, p.1 • f (circleMap 0 p.1 p.2) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  let s := {p : ℝ × ℝ | p.1 < Q}
  have hms : MeasurableSet s := measurable_fst (measurableSet_Iio)
  have hfun : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • (ball (0 : ℂ) Q).indicator f (Complex.polarCoord.symm p))
      (s.indicator (fun p : ℝ × ℝ => p.1 • f (circleMap 0 p.1 p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    intro p hp
    have hp₀ : 0 < p.1 := hp.1
    have hcircle : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [circleMap, Complex.exp_mul_I]
    have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) Q ↔ p ∈ s := by
      simp [s, mem_ball, dist_zero_right, abs_of_pos hp₀]
    dsimp only
    by_cases hp₁ : p ∈ s
    · rw [Set.indicator_of_mem (hmem.mpr hp₁), Set.indicator_of_mem hp₁, hcircle]
    · rw [Set.indicator_of_notMem (mt hmem.mp hp₁), Set.indicator_of_notMem hp₁, smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hfun, integral_indicator hms,
    Measure.restrict_restrict hms]
  have hs : s ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) = Ioo (0 : ℝ) Q ×ˢ Ioo (-π) π := by
    ext p
    simp only [s, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioi, mem_Ioo]
    tauto
  rw [hs]

theorem area_mean_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg₀ : g 0 = 0) :
    (∫ z in ball (0 : ℂ) 1, g z) = 0 := by
  rw [polar_ball _ 1]
  let f : ℝ × ℝ → ℂ := fun p => p.1 • g (circleMap 0 p.1 p.2)
  change (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π, f p) = 0
  by_cases hi : IntegrableOn f (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π)
  · rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    change (∫ t in Ioo (-π) π, r • g (circleMap 0 r t)) = 0
    rw [integral_smul, restrict_Ioo_eq_restrict_Ioc]
    have hπ := Real.pi_pos
    rw [← intervalIntegral.integral_of_le (by linarith : -π ≤ π)]
    have hc : DiffContOnCl ℂ g (ball 0 |r|) := by
      rw [abs_of_pos hr.1]
      exact hg.diffContOnCl_ball (closedBall_subset_ball hr.2)
    have hac : Real.circleAverage g 0 r = 0 := hc.circleAverage.trans hg₀
    rw [Real.circleAverage_eq_integral_add (-π),
      intervalIntegral.integral_comp_add_right (fun θ => g (circleMap 0 r θ))] at hac
    have hconst : (2 * π)⁻¹ ≠ 0 := by positivity
    have hzero : (∫ θ in -π..π, g (circleMap 0 r θ)) = 0 := by
      apply (smul_eq_zero.mp ?_).resolve_left hconst
      have harg : (2 * π) + -π = π := by ring
      simpa only [zero_add, harg] using hac
    rw [hzero, smul_zero]
  · exact integral_undef hi

end BergmanGap

open MeasureTheory Set Metric Filter Complex Real
open scoped Topology Real ComplexConjugate

namespace BergmanGap

theorem schwarz_integral {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hg₀ : g 0 = 0) :
    EqOn (fun w => circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • ((g ζ).re : ℂ)) 0 R)
      g (ball 0 R) := by
  let u : ℂ → ℝ := fun z => (g z).re
  let G : ℂ → ℂ :=
    fun w => circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (u ζ : ℂ)) 0 R
  have hcen : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hu : CircleIntegrable u 0 R :=
    (Complex.continuous_re.comp_continuousOn (hg.continuousOn.mono (sphere_subset_closedBall))).circleIntegrable hR.le
  have huc : CircleIntegrable (fun ζ => (u ζ : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (hg.continuousOn.mono (sphere_subset_closedBall)))).circleIntegrable hR.le
  have han : AnalyticOnNhd ℂ G (ball 0 R) :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul huc
  have hd : DiffContOnCl ℂ g (ball 0 R) := .mk_ball
    (hg.differentiableOn.mono ball_subset_closedBall) hg.continuousOn
  have hreal : ∀ w ∈ ball (0 : ℂ) R, (G w).re = (g w).re := by
    intro w hw
    rw [show (G w).re = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • u) 0 R from
      re_circleAverage_herglotzRieszKernel_smul hu hw]
    exact InnerProductSpace.HarmonicOnNhd.circleAverage_re_herglotzRieszKernel_smul
      (fun z hz => (hg z hz).harmonicAt_re) hw
  have hconst : ∃ c : ℂ, ∀ w ∈ ball (0 : ℂ) R, G w - g w = c :=
    (han.sub (hg.mono ball_subset_closedBall)).eq_const_of_re_eq_const
      (fun w hw => by change (G w - g w).re = (0 : ℝ); rw [Complex.sub_re, hreal w hw, sub_self])
      isOpen_ball (convex_ball (0 : ℂ) R |>.isConnected ⟨0, hcen⟩)
  obtain ⟨c, hc⟩ := hconst
  have hG₀ : G 0 = 0 := by
    rw [show G 0 = circleAverage (fun ζ => (u ζ : ℂ)) 0 R from ?_]
    · have hRe : circleAverage u 0 R = 0 := by
        rw [show circleAverage u 0 R = (circleAverage g 0 R).re from
          (Complex.reCLM.circleAverage_comp_comm
            (hg.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hR.le))]
        have hc : DiffContOnCl ℂ g (ball 0 |R|) := by simpa [abs_of_pos hR] using hd
        simpa [hg₀] using congrArg Complex.re hc.circleAverage
      simpa [Function.comp_def, hRe] using Complex.ofRealCLM.circleAverage_comp_comm hu
    · apply circleAverage_congr_sphere
      intro k hk
      have hne : k ≠ 0 := by
        intro h
        subst k
        exact hR.ne (by simpa [abs_of_pos hR] using hk)
      simp [herglotzRieszKernel_def, hne]
  intro w hw
  have hz := hc 0 hcen
  rw [hG₀, hg₀, sub_zero] at hz
  exact sub_eq_zero.mp ((hc w hw).trans hz.symm)

theorem schwarz_derivative {g : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hg₀ : g 0 = 0) (hw : w ∈ ball 0 R) :
    deriv g w = circleAverage (fun ζ => (2 * ζ / (ζ - w) ^ 2) * ((g ζ).re : ℂ)) 0 R := by
  have hR := pos_of_mem_ball hw
  have huc : CircleIntegrable (fun ζ => ((g ζ).re : ℂ)) 0 R :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (hg.continuousOn.mono (sphere_subset_closedBall)))).circleIntegrable hR.le
  have hd := hasDerivAt_circleAverage_herglotzRieszKernel_smul huc hw
  have hEq : g =ᶠ[𝓝 w] (fun x => circleAverage
      (fun ζ => herglotzRieszKernel 0 x ζ • ((g ζ).re : ℂ)) 0 R) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    exact (schwarz_integral hR hg hg₀ hx).symm
  exact (hd.congr_of_eventuallyEq hEq).deriv

end BergmanGap

namespace BergmanGap

private theorem kernel_norm_symm (r R x y : ℝ) :
    ‖circleMap 0 R x - circleMap 0 r y‖ ^ 2 =
      ‖circleMap 0 R y - circleMap 0 r x‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, circleMap_zero, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
  linear_combination (R^2-r^2) * (Real.sin_sq_add_cos_sq x - Real.sin_sq_add_cos_sq y)

/-- Averaging the differentiated Schwarz formula reduces its kernel to the Poisson kernel. -/
theorem angular_deriv_bound {g : ℂ → ℂ} {R r : ℝ} (hr : 0 ≤ r) (hRr : r < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hg₀ : g 0 = 0) :
    (∫ θ in 0..(2 * π), ‖deriv g (circleMap 0 r θ)‖) ≤
      (2 * R / (R ^ 2 - r ^ 2)) * ∫ θ in 0..(2 * π), |(g (circleMap 0 R θ)).re| := by
  have hR : 0 < R := hr.trans_lt hRr
  have hp : 0 < 2 * π := Real.two_pi_pos
  have hden : 0 < R ^ 2 - r ^ 2 := by nlinarith
  let u : ℝ → ℝ := fun θ => |(g (circleMap 0 R θ)).re|
  let d : ℝ → ℝ := fun θ => ‖deriv g (circleMap 0 r θ)‖
  let kernel : ℝ → ℝ → ℝ := fun x y => 1 / ‖circleMap 0 R x - circleMap 0 r y‖ ^ 2
  let integrand : ℝ → ℝ → ℝ := fun y x => kernel x y * u x
  have hin (y : ℝ) : circleMap 0 r y ∈ ball (0 : ℂ) R := by
    rwa [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hr]
  have hn (x y : ℝ) : circleMap 0 R x - circleMap 0 r y ≠ 0 :=
    sub_ne_zero.mpr (circleMap_ne_mem_ball (hin y) x)
  have hu : Continuous u := by
    unfold u
    exact continuous_abs.comp (Complex.continuous_re.comp
      (hg.continuousOn.comp_continuous (continuous_circleMap 0 R)
        (fun θ => circleMap_mem_closedBall 0 hR.le θ)))
  have hd : Continuous d := by
    unfold d
    exact ((hg.mono ball_subset_closedBall).deriv.continuousOn.comp_continuous
      (continuous_circleMap 0 r) hin).norm
  have hk : Continuous (Function.uncurry kernel) := by
    unfold kernel
    exact continuous_const.div (by fun_prop)
      (fun p => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn p.1 p.2)))
  have hi : Continuous (Function.uncurry integrand) := by
    unfold integrand Function.uncurry
    exact (hk.comp continuous_swap).mul (hu.comp continuous_snd)
  have hcoe (y : ℝ) : d y ≤ (2 * π)⁻¹ * (2 * R) *
      ∫ x in 0..(2 * π), integrand y x := by
    rw [show d y = ‖deriv g (circleMap 0 r y)‖ from rfl,
      schwarz_derivative hg hg₀ (hin y), Real.circleAverage_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    have hPoint (x : ℝ) : ‖(2 * circleMap 0 R x / (circleMap 0 R x - circleMap 0 r y) ^ 2) *
        ((g (circleMap 0 R x)).re : ℂ)‖ = (2 * R) * integrand y x := by
      simp [norm_pow, norm_circleMap_zero, abs_of_pos hR, integrand, kernel, u]
      ring
    grw [intervalIntegral.norm_integral_le_integral_norm hp.le]
    simp_rw [hPoint, intervalIntegral.integral_const_mul, mul_assoc]
    rfl
  have hnorm (x : ℝ) : (∫ y in 0..(2 * π), kernel x y) = (2 * π) / (R ^ 2 - r ^ 2) := by
    have H := (InnerProductSpace.harmonicOnNhd_const (s := closedBall (0 : ℂ) R) (1 : ℝ)).circleAverage_poissonKernel_smul (hin x)
    have heq : (poissonKernel 0 (circleMap 0 r x) • (fun _ : ℂ => (1 : ℝ))) =
        fun y => (‖y‖ ^ 2 - ‖circleMap 0 r x‖ ^ 2) / ‖y - circleMap 0 r x‖ ^ 2 := by
      funext y
      change poissonKernel 0 (circleMap 0 r x) y * 1 = _
      simp [poissonKernel_def]
    rw [heq, Real.circleAverage_def, smul_eq_mul] at H
    have hPoint (y : ℝ) :
        (‖circleMap 0 R y‖ ^ 2 - ‖circleMap 0 r x‖ ^ 2) /
            ‖circleMap 0 R y - circleMap 0 r x‖ ^ 2 =
        (R ^ 2 - r ^ 2) * kernel x y := by
      simp only [norm_circleMap_zero, abs_of_pos hR, abs_of_nonneg hr, kernel,
        kernel_norm_symm r R y x, div_eq_mul_inv, one_mul]
    simp_rw [hPoint, intervalIntegral.integral_const_mul] at H
    apply (eq_div_iff hden.ne').2
    field_simp [hp.ne'] at H
    linarith
  have hprod : IntegrableOn (Function.uncurry integrand)
      (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) (volume.prod volume) :=
    (hi.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hJ : Continuous (fun y => ∫ x in 0..(2 * π), integrand y x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ)) hi 0 (2 * π)
  have hJi := hJ.intervalIntegrable (μ := (volume : Measure ℝ)) 0 (2 * π)
  calc
    _ ≤ ∫ y in 0..(2 * π), ((2 * π)⁻¹ * (2 * R)) * ∫ x in 0..(2 * π), integrand y x :=
      intervalIntegral.integral_mono_on hp.le (hd.intervalIntegrable _ _) (hJi.const_mul _)
        (fun y _ => hcoe y)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap
        (by rwa [Measure.volume_eq_prod])]
      have H (x : ℝ) : (∫ y in 0..(2 * π), integrand y x) =
          ((2 * π) / (R ^ 2 - r ^ 2)) * u x := by
        simp only [integrand, intervalIntegral.integral_mul_const, hnorm]
      simp_rw [H, intervalIntegral.integral_const_mul]
      change (2 * π)⁻¹ * (2 * R) * ((2 * π) / (R ^ 2 - r ^ 2) * _) = _
      field_simp [hp.ne', hden.ne']
      rfl

end BergmanGap

namespace BergmanGap

open intervalIntegral

private noncomputable def angle (f : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in 0..(2 * π), f (circleMap 0 r θ)

private theorem continuousOn_angle {f : ℂ → ℝ} (hf : ContinuousOn f (ball 0 1)) :
    ContinuousOn (angle f) (Ioo (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : Ioo (-1 : ℝ) 1 × ℝ => f (circleMap 0 p.1.val p.2))
  apply hf.comp_continuous (by fun_prop)
  intro ⟨t, θ⟩
  rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_lt]
  exact t.property

private theorem disk_angle {f : ℂ → ℝ} {Q : ℝ} (hQ : 0 < Q)
    (hf : ContinuousOn f (closedBall 0 Q)) :
    (∫ z in ball (0 : ℂ) Q, f z) = ∫ r in 0..Q, r * angle f r := by
  rw [polar_ball]
  let F : ℝ × ℝ → ℝ := fun p => p.1 * f (circleMap 0 p.1 p.2)
  change (∫ p in Ioo (0 : ℝ) Q ×ˢ Ioo (-π) π, F p) = _
  have H : ContinuousOn F (Icc (0 : ℝ) Q ×ˢ Icc (-π) π) := by
    apply continuous_fst.continuousOn.mul
    refine hf.comp (by fun_prop) ?_
    intro x hx
    exact closedBall_subset_closedBall hx.1.2 (circleMap_mem_closedBall 0 hx.1.1 x.2)
  have hi := (H.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, integral_of_le hQ.le, ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
  change (∫ θ in Ioo (-π) π, r * f (circleMap 0 r θ)) = r * angle f r
  rw [MeasureTheory.integral_const_mul, restrict_Ioo_eq_restrict_Ioc, ← integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  congr 1
  have ha := circleAverage_eq_integral_add (f := f) (c := 0) (R := r) (-π)
  rw [integral_comp_add_right (fun θ => f (circleMap 0 r θ))] at ha
  simp only [zero_add, show 2 * π + -π = π by ring, circleAverage_def, smul_eq_mul] at ha
  exact (mul_left_cancel₀ (by positivity : (2 * π)⁻¹ ≠ 0) ha).symm

private theorem radial_norm {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hg₀ : g 0 = 0) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    angle (fun z => ‖g z‖) r ≤ ∫ t in 0..r, angle (fun z => ‖deriv g z‖) t := by
  let d : ℝ → ℝ → ℝ := fun t θ => ‖deriv g (circleMap 0 t θ)‖
  have hpos (t : ℝ) (ht : t ∈ Icc 0 r) (θ : ℝ) : circleMap 0 t θ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hr₁
  have hd : ContinuousOn d.uncurry (Icc (0 : ℝ) r ×ˢ Set.univ) :=
    (hg.deriv.continuousOn.comp (by fun_prop) (fun p hp => hpos p.1 hp.1 p.2)).norm
  have hθ (θ : ℝ) : ‖g (circleMap 0 r θ)‖ ≤ ∫ t in 0..r, d t θ := by
    let c := circleMap 0 1 θ
    have hc : ‖c‖ = 1 := by simp [c, norm_circleMap_zero]
    have hcs (t : ℝ) : (t : ℂ) * c = circleMap 0 t θ := by simp [c, circleMap_zero]
    have hh (t : ℝ) (ht : t ∈ uIcc 0 r) :
        HasDerivAt (fun s : ℝ => g ((s : ℂ) * c)) (deriv g ((t : ℂ) * c) * c) t := by
      have hstay : (t : ℂ) * c ∈ ball (0 : ℂ) 1 := by
        rw [hcs]; exact hpos t (by simpa [uIcc_of_le hr] using ht) θ
      simpa [Function.comp_def] using (((hg _ hstay).differentiableAt.hasDerivAt).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const c)).comp_ofReal
    have hcont : ContinuousOn (fun t : ℝ => deriv g ((t : ℂ) * c) * c) (uIcc 0 r) := by
      apply (hg.deriv.continuousOn.comp (by fun_prop) ?_).mul continuousOn_const
      intro t ht
      change (t : ℂ) * c ∈ ball (0 : ℂ) 1
      rw [hcs]
      exact hpos t (by simpa [uIcc_of_le hr] using ht) θ
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hh hcont.intervalIntegrable
    rw [hcs, ofReal_zero, zero_mul, hg₀, sub_zero] at H
    rw [← H]
    refine (intervalIntegral.norm_integral_le_integral_norm hr).trans_eq ?_
    congr 1
    ext t
    simp [hc, hcs, d]
  have hp : 0 < 2 * π := Real.two_pi_pos
  have hcont : Continuous (fun θ => ‖g (circleMap 0 r θ)‖) :=
    (hg.continuousOn.comp_continuous (continuous_circleMap 0 r)
      (hpos r ⟨hr, le_rfl⟩)).norm
  have hprod : IntegrableOn (fun p : ℝ × ℝ => d p.2 p.1)
      (uIoc 0 (2 * π) ×ˢ uIoc 0 r) := by
    apply ((hd.comp continuous_swap.continuousOn (by intro p hp'; exact ⟨by simpa [uIcc_of_le hr] using hp'.2, trivial⟩))
      |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hI : IntervalIntegrable (fun θ => ∫ t in 0..r, d t θ) volume 0 (2 * π) := by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hprod
    rw [intervalIntegrable_iff]
    simp only [intervalIntegral.integral_of_le hr]
    rw [← uIoc_of_le hr]
    exact hprod.integral_prod_left
  refine (intervalIntegral.integral_mono_on hp.le (hcont.intervalIntegrable _ _) hI
    (fun θ _ => hθ θ)).trans_eq ?_
  exact intervalIntegral_intervalIntegral_swap hprod

end BergmanGap

namespace BergmanGap

open intervalIntegral

/-- Integrate the radial derivative on a disk compactly contained in the unit disk. -/
private theorem truncated_bound {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hg₀ : g 0 = 0) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    (∫ z in ball (0 : ℂ) q, ‖g z‖) ≤
      16 * ∫ z in ball (0 : ℂ) ((1 + q) / 2), |(g z).re| := by
  let F := angle (fun z => ‖g z‖)
  let A := angle (fun z => |(g z).re|)
  let B := angle (fun z => ‖deriv g z‖)
  let J := fun t => ∫ s in 0..t, B s
  let p := fun t : ℝ => (q^2-t^2)/2
  let Q := (1+q)/2
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hQ₁ : Q < 1 := by dsimp [Q]; linarith
  have hcF := continuousOn_angle hg.continuousOn.norm
  have hcA := continuousOn_angle ((Complex.continuous_re.comp_continuousOn hg.continuousOn).abs)
  have hcB := continuousOn_angle hg.deriv.continuousOn.norm
  have hi_sub {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) : uIcc 0 x ⊆ Ioo (-1 : ℝ) 1 := by
    rw [uIcc_of_le hx]
    exact Icc_subset_Ioo (by norm_num) hx₁
  have hiB : IntervalIntegrable B volume 0 q :=
    (hcB.mono (hi_sub hq.le hq₁)).intervalIntegrable
  have hiJ : ContinuousOn J (uIcc 0 q) := intervalIntegral.continuousOn_primitive_interval
    ((hcB.mono (hi_sub hq.le hq₁)).integrableOn_compact isCompact_uIcc)
  have hJ' (t : ℝ) (ht : t ∈ Ioo (min 0 q) (max 0 q)) : HasDerivAt J (B t) t := by
    have htr : 0 < t ∧ t < q := by simpa [min_eq_left hq.le, max_eq_right hq.le] using ht
    have ht₁ : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [htr.1], htr.2.trans hq₁⟩
    have hcont := (hcB t ht₁).continuousAt (isOpen_Ioo.mem_nhds ht₁)
    apply intervalIntegral.integral_hasDerivAt_right
      ((hcB.mono (hi_sub htr.1.le ht₁.2)).intervalIntegrable)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcB t ht₁
    · exact hcont
  have hp' (t : ℝ) : HasDerivAt p (-t) t := by
    unfold p
    simpa using (((hasDerivAt_const t (q ^ 2)).sub ((hasDerivAt_id t).pow 2)).div_const 2) |>.congr_deriv (by simp; ring)
  have hbyparts : (∫ t in 0..q, t * J t) = ∫ t in 0..q, p t * B t := by
    have H := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := p) (v := J) (u' := fun t => -t) (v' := B)
      (fun t ht => (hp' t).continuousAt.continuousWithinAt) hiJ
      (fun t _ => hp' t) hJ' (continuous_id.neg.intervalIntegrable _ _) hiB
    simpa [J, p, intervalIntegral.integral_neg] using H.symm
  have nonneg_angle {f : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (t : ℝ) : 0 ≤ angle f t :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun θ _ => hf _)
  have hA (t : ℝ) : 0 ≤ A t := nonneg_angle (fun _ => abs_nonneg _) t
  have hB (t : ℝ) : 0 ≤ B t := nonneg_angle (fun _ => norm_nonneg _) t
  have hK (t : ℝ) (ht : t ∈ Icc 0 q) : p t * B t ≤ 4 * A ((1+t)/2) := by
    let R := (1+t)/2
    have ht₁ : t < 1 := lt_of_le_of_lt ht.2 hq₁
    have htR : t < R := by dsimp [R]; linarith
    have hR₁ : R < 1 := by dsimp [R]; linarith
    have hD : 0 < R^2-t^2 := by nlinarith [ht.1]
    have hb : B t ≤ (2 * R / (R^2-t^2)) * A R :=
      angular_deriv_bound ht.1 htR (hg.mono (closedBall_subset_ball hR₁)) hg₀
    have ht0 : 0 ≤ 1-t := by linarith
    have hp₁ : p t ≤ 1-t := by
      dsimp [p]
      nlinarith [sq_nonneg (1-t)]
    have hcoeff : (1-t) * (2 * R / (R^2-t^2)) ≤ 4 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hD).2
      dsimp [R]
      nlinarith [mul_nonneg ht.1 (by linarith : 0 ≤ 1-t)]
    calc
      p t * B t ≤ (1-t) * B t := mul_le_mul_of_nonneg_right hp₁ (hB t)
      _ ≤ (1-t) * ((2 * R/(R^2-t^2)) * A R) := mul_le_mul_of_nonneg_left hb ht0
      _ = ((1-t) * (2 * R/(R^2-t^2))) * A R := by ring
      _ ≤ 4 * A R := mul_le_mul_of_nonneg_right hcoeff (hA R)
  have hca : ContinuousOn (fun t => A ((1+t)/2)) (uIcc 0 q) := by
    apply hcA.comp (by fun_prop)
    intro t ht
    rw [uIcc_of_le hq.le] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hia : IntervalIntegrable A volume (1/2) Q := by
    apply ContinuousOn.intervalIntegrable
    apply hcA.mono
    rw [uIcc_of_le (by dsimp [Q]; linarith)]
    exact Icc_subset_Ioo (by norm_num) hQ₁
  have hsub : (∫ t in 0..q, 4 * A ((1+t)/2)) = 8 * ∫ s in (1/2)..Q, A s := by
    rw [intervalIntegral.integral_const_mul]
    have hfun : (fun t : ℝ => A ((1+t)/2)) = (fun t => A ((1/2)*t + 1/2)) := by
      funext t
      congr 1
      ring
    rw [hfun, integral_comp_mul_add A (by norm_num : (1:ℝ)/2 ≠ 0) (1/2)]
    simp only [mul_zero, zero_add, smul_eq_mul]
    rw [show (1/2 : ℝ)*q + 1/2 = Q by dsimp [Q]; ring]
    norm_num
    ring
  have htarget : IntervalIntegrable (fun t => t * A t) volume 0 Q :=
    (continuous_id.continuousOn.mul (hcA.mono (hi_sub hQ.le hQ₁))).intervalIntegrable
  have hreal : ContinuousOn (fun z => |(g z).re|) (closedBall (0 : ℂ) Q) :=
    (Complex.continuous_re.comp_continuousOn
      (hg.continuousOn.mono (closedBall_subset_ball hQ₁))).abs
  change (∫ z in ball (0 : ℂ) q, ‖g z‖) ≤ 16 * ∫ z in ball (0 : ℂ) Q, |(g z).re|
  rw [disk_angle hq (hg.continuousOn.mono (closedBall_subset_ball hq₁)).norm,
    disk_angle hQ hreal]
  calc
    (∫ t in 0..q, t * F t) ≤ ∫ t in 0..q, t*J t :=
      integral_mono_on hq.le
        ((hcF.mono (hi_sub hq.le hq₁)).intervalIntegrable.continuousOn_mul continuous_id.continuousOn)
        (hiJ.intervalIntegrable.continuousOn_mul continuous_id.continuousOn)
        (fun t ht => mul_le_mul_of_nonneg_left
          (radial_norm hg hg₀ ht.1 (ht.2.trans_lt hq₁)) ht.1)
    _ = ∫ t in 0..q, p t * B t := hbyparts
    _ ≤ ∫ t in 0..q, 4 * A ((1+t)/2) :=
      integral_mono_on hq.le
        (hiB.continuousOn_mul (by unfold p; fun_prop))
        (hca.intervalIntegrable.const_mul _)
        hK
    _ = 8 * ∫ s in (1/2)..Q, A s := hsub
    _ ≤ 8 * ∫ s in (1/2)..Q, 2 * (s * A s) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hk : (1/2 : ℝ) ≤ Q := by dsimp [Q]; linarith
      have hsubI : uIcc (1/2 : ℝ) Q ⊆ uIcc 0 Q := by
        rw [uIcc_of_le hk, uIcc_of_le hQ.le]
        exact Icc_subset_Icc_left (by norm_num)
      apply integral_mono_on hk hia ((htarget.mono_set hsubI).const_mul _)
      intro t ht
      nlinarith [mul_nonneg (show 0 ≤ t - 1/2 by linarith [ht.1]) (hA t)]
    _ = 16 * ∫ s in (1/2)..Q, s * A s := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ 16 * ∫ s in 0..Q, s * A s := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine integral_mono_interval (by norm_num) (by dsimp [Q]; linarith) le_rfl ?_ htarget
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg hx.1.le (hA x)

end BergmanGap

namespace BergmanGap

theorem area_bound (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) (hg₀ : g 0 = 0)
    (hi : IntegrableOn g (ball 0 1)) :
    (∫ z in ball (0 : ℂ) 1, ‖g z‖) ≤ 16 * ∫ z in ball (0 : ℂ) 1, |(g z).re| := by
  let q : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 2)
  have hq₀ (n : ℕ) : 0 < q n := by
    have hn : 0 ≤ (n:ℝ) := by positivity
    dsimp [q]
    have : 1 / ((n:ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).2 (by linarith)
    linarith
  have hq₁ (n : ℕ) : q n < 1 := by
    dsimp [q]
    have : 0 < 1 / ((n:ℝ) + 2) := by positivity
    linarith
  have hmono : Monotone q := by
    intro i j hij
    dsimp [q]
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hlim : Tendsto q atTop (𝓝 (1 : ℝ)) := by
    dsimp [q]
    rw [← sub_zero (1:ℝ)]
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
    simpa [Nat.cast_add, add_assoc, show (1:ℝ) + 1 = 2 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub H
  have hunion : (⋃ n : ℕ, ball (0 : ℂ) (q n)) = ball 0 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact ball_subset_ball (hq₁ n).le hn
    · intro hz
      have hE : ∀ᶠ n in atTop, dist z 0 < q n := hlim.eventually (eventually_gt_nhds hz)
      obtain ⟨n, hn⟩ := hE.exists
      exact mem_iUnion.2 ⟨n, hn⟩
  have hI : Tendsto (fun n => ∫ z in ball (0 : ℂ) (q n), ‖g z‖) atTop
      (𝓝 (∫ z in ball (0 : ℂ) 1, ‖g z‖)) := by
    rw [← hunion]
    apply tendsto_setIntegral_of_monotone (fun _ => measurableSet_ball)
      (fun _ _ hij => ball_subset_ball (hmono hij))
    rw [hunion]
    exact hi.norm
  apply le_of_tendsto hI
  apply Eventually.of_forall
  intro n
  refine (truncated_bound (hg.analyticOnNhd isOpen_ball) hg₀ (hq₀ n) (hq₁ n)).trans ?_
  have hbound : (1 + q n) / 2 ≤ 1 := by linarith [hq₁ n]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hr : IntegrableOn (fun z => |(g z).re|) (ball 0 1) := by
    apply hi.norm.mono' (continuous_abs.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable hi.aestronglyMeasurable))
    exact Eventually.of_forall fun z => by simpa [abs_abs] using Complex.abs_re_le_norm (g z)
  exact setIntegral_mono_set hr (Eventually.of_forall fun _ => abs_nonneg _)
    (ball_subset_ball hbound).eventuallyLE

end BergmanGap

namespace BergmanGap

open OMA.S_mo_506221

theorem denominator_pos {h : ℂ → ℂ} (hh : ContinuousOn h disk)
    (hi : MemLp h 2 (volume.restrict disk))
    (hn : ∃ z ∈ disk, h z ≠ 0) : 0 < ∫ z in disk, ‖h z‖ ^ 2 := by
  have hm := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).1 hi
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => sq_nonneg ‖h z‖)) hm).2
  rw [Set.inter_comm]
  apply IsOpen.measure_pos volume
  · rw [Function.support_eq_preimage]
    exact (hh.norm.pow 2).isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
  · obtain ⟨z, hz, hne⟩ := hn
    exact ⟨z, hz, pow_ne_zero _ (norm_ne_zero_iff.mpr hne)⟩

theorem disproof_of_bound (L : ℝ) (hL : 0 < L)
    (bound : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g disk → g 0 = 0 →
      IntegrableOn g disk → (∫ z in disk, ‖g z‖) ≤ L * ∫ z in disk, |(g z).re|) :
    ¬ OMA.S_mo_506221.claim := by
  intro target
  let S : Set ℝ := {r | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h disk ∧ h 0 = 0 ∧
      MemLp h 2 (volume.restrict disk) ∧ (∃ z ∈ disk, h z ≠ 0) ∧ r = ratio h}
  change sSup S = 1 at target
  have hS : S.Nonempty := by
    by_contra! hn
    rw [hn, Real.sSup_empty] at target
    norm_num at target
  have hgap : sSup S ≤ 1 - 1/(18 * L ^ 2) := by
    apply csSup_le hS
    rintro r ⟨h, hh, hzero, hlp, hne, rfl⟩
    have hsq : IntegrableOn (fun z => h z ^ 2) disk := by
      have hs := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
      apply hs.mono' (hlp.aestronglyMeasurable.pow 2)
      exact Filter.Eventually.of_forall fun z => by simp [norm_pow]
    have hg : DifferentiableOn ℂ (fun z => h z ^ 2) disk := hh.pow 2
    have hg₀ : h 0 ^ 2 = 0 := by rw [hzero]; norm_num
    have hlarge := bound _ hg hg₀ hsq
    simp only [norm_pow] at hlarge
    have hmean : (∫ z in disk, (h z ^ 2).re) = 0 := by
      have H : (∫ z in disk, h z ^ 2) = 0 := area_mean_zero hg hg₀
      change (∫ z in disk, Complex.reCLM (h z ^ 2)) = 0
      rw [Complex.reCLM.integral_comp_comm hsq, H, map_zero]
    have H := uniform_gap hlp hL hmean hlarge (denominator_pos hh.continuousOn hlp hne)
    have hp : π ≠ 0 := Real.pi_ne_zero
    have hratio :
        ratio h = Real.sqrt 2 * (∫ z in disk, ‖h z‖ * |(h z).re|) / (∫ z in disk, ‖h z‖ ^ 2) := by
      unfold ratio normalizedAreaIntegral
      have hn := (denominator_pos hh.continuousOn hlp hne).ne'
      field_simp [hp, hn]
    rwa [hratio]
  rw [target] at hgap
  have : 0 < (1 : ℝ) / (18 * L ^ 2) := by positivity
  linarith

end BergmanGap

theorem OMA.disproof : ¬ OMA.S_mo_506221.claim :=
  BergmanGap.disproof_of_bound 16 (by norm_num) BergmanGap.area_bound

#print axioms OMA.disproof
