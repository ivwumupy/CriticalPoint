module

import CriticalPoint.Analysis.WeakJetC3Bound
import CriticalPoint.Analysis.BallAveragePointBound
public import CriticalPoint.Analysis.WeakL2Jet
public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Local C² convergence from L² convergence and uniform weak jets

On the native model `Plane`, a family of smooth scalars converging in the
actual restricted L² norm to a smooth limit, with a common order-six
`HasL2WeakJet` bound for the family and limit, converges uniformly together
with its native iterated Fréchet derivatives through order two on each
smaller closed ball. The filter is arbitrary; no parameter continuity or
classical derivative bound is assumed.

The interior estimate `exists_local_C3_bound_of_hasL2WeakJet_six` first gives a
common C³ bound on an intermediate ball. Subtracting the limit and comparing
L² with L¹ on this finite-volume ball makes the integral norm tend to zero.
The ball-average estimate and common Lipschitz bound then give uniform
convergence of values. For a Banach-valued function bounded by `A` on a
radius-`t` ball, whose derivative is `K`-Lipschitz, a finite difference gives
`‖Df(x)‖ ≤ 2 * A / t + K * t`. Choosing `t` before the filter neighborhood and
applying this estimate twice on nested balls proves convergence of the first
and second derivatives. Native curry norm identities identify these with the
multilinear operator norms in the conclusion.

The analytic estimate is first proved on `ℂ`. To apply it on the native model
`Plane`, use the real linear isometry matching the actual standard orthonormal
bases in the weak-jet definitions. Pulling back compact tests and inducting on
jet order transports every weak derivative with the same bound. This isometry
preserves the actual volumes, balls and multilinear derivative norms, giving
the stated `Plane` conclusion without any coordinate hypotheses.

This is the quantitative local regularity input to the parameter and metric
stability arguments supporting Gu–Yau, `critical-points.pdf`, Theorem 1.2,
p. 2. The underlying elliptic/Sobolev regularity is used in Uhlenbeck,
*Generic Properties of Eigenfunctions*, pp. 1063–1064 and 1067. All weak jets,
derivatives and integrals use the production definitions and planar volume;
the downstream surface arguments retain their actual geometric structures.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff

namespace CriticalPoint

private theorem norm_fderiv_le_of_uniform_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} {t A K : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hf : ∀ y ∈ closedBall x t, DifferentiableAt ℝ f y)
    (hval : ∀ y ∈ closedBall x t, ‖f y‖ ≤ A)
    (hder : ∀ y ∈ closedBall x t, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * t) :
    ‖fderiv ℝ f x‖ ≤ 2 * A / t + K * t := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + t • v
  have hx : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hdist : ‖y - x‖ = t := by simp [y, norm_smul, hv, abs_of_pos ht]
  have hy : y ∈ closedBall x t := by simp only [mem_closedBall, dist_eq_norm, hdist, le_refl]
  have herr := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le' hf hder hx hy
  rw [hdist] at herr
  have hlinear : ‖fderiv ℝ f x (y - x)‖ = t * ‖fderiv ℝ f x v‖ := by
    simp [y, norm_smul, abs_of_pos ht]
  have htriangle := norm_sub_le (f y - f x) (f y - f x - fderiv ℝ f x (y - x))
  have heq : f y - f x - (f y - f x - fderiv ℝ f x (y - x)) =
      fderiv ℝ f x (y - x) := by abel
  rw [heq, hlinear] at htriangle
  have hval' := (norm_sub_le (f y) (f x)).trans (add_le_add (hval y hy) (hval x hx))
  have hh := htriangle.trans (add_le_add hval' herr)
  have hc : (2 * A / t) * t = 2 * A := div_mul_cancel₀ _ ht.ne'
  nlinarith

private theorem tendstoUniformlyOn_fderiv_zero
    {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter α} {f : α → E → F} {a : E} {r R K : ℝ}
    (hrR : r < R) (hK : 0 ≤ K)
    (hf : ∀ᶠ i in l, ∀ x ∈ closedBall a R, DifferentiableAt ℝ (f i) x)
    (hder : ∀ᶠ i in l, LipschitzOnWith (NNReal.mk K hK) (fderiv ℝ (f i)) (closedBall a R))
    (hlim : TendstoUniformlyOn f 0 l (closedBall a R)) :
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (f i)) 0 l (closedBall a r) := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  let t := min ((R - r) / 2) (ε / (4 * (K + 1)))
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have htR : t + r ≤ R := by have := min_le_left ((R - r) / 2) (ε / (4 * (K + 1))); dsimp only [t]; linarith
  have htK : K * t < ε / 2 := by
    have htle : t ≤ ε / (4 * (K + 1)) := min_le_right _ _
    have hprod : t * (4 * (K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp htle
    nlinarith
  have hsmall := hlim (ε * t / 8) (by positivity)
  filter_upwards [hf, hder, hsmall] with i hfi hdi hi x hx
  have hsub : closedBall x t ⊆ closedBall a R := by
    intro y hy
    have hy' := mem_closedBall.mp hy
    have hx' := mem_closedBall.mp hx
    exact mem_closedBall.mpr ((dist_triangle y x a).trans (by linarith))
  have hb := norm_fderiv_le_of_uniform_bound ht (by positivity : 0 ≤ ε * t / 8) hK
    (fun y hy ↦ hfi y (hsub hy))
    (fun y hy ↦ (by simpa using hi y (hsub hy) : ‖f i y‖ < ε * t / 8).le)
    (fun y hy ↦ by
      have h := hdi.dist_le_mul y (hsub hy) x (closedBall_subset_closedBall hrR.le hx)
      change dist (fderiv ℝ (f i) y) (fderiv ℝ (f i) x) ≤ K * dist y x at h
      have h' : ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≤ K * dist y x := by
        simpa only [dist_eq_norm] using h
      exact h'.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hK))
  have hεt : 2 * (ε * t / 8) / t = ε / 4 := by field_simp; ring
  simpa only [Pi.zero_apply, dist_zero_left] using hb.trans_lt (by rw [hεt]; linarith)

private theorem tendsto_integral_norm_of_L2_zero
    {α X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {l : Filter α} {f : α → X → ℝ}
    (hf : ∀ᶠ i in l, MemLp (f i) 2 μ)
    (hlim : Tendsto (fun i ↦ eLpNorm (f i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, ‖f i x‖ ∂μ) l (𝓝 0) := by
  have hlim1 : Tendsto (fun i ↦ eLpNorm (f i) 1 μ) l (𝓝 0) := by
    have hmul := ENNReal.Tendsto.mul_const
      (b := μ univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal))
      hlim (Or.inr (by norm_num))
    simp only [zero_mul] at hmul
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ bot_le)
    filter_upwards [hf] with i hi
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hi.aestronglyMeasurable
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hlim1
  simp only [ENNReal.toReal_zero] at hreal
  apply hreal.congr'
  filter_upwards [hf] with i hi
  rw [Function.comp_apply, integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]

private theorem tendstoUniformlyOn_zero_of_L2_of_lipschitz
    {α : Type*} {l : Filter α} {f : α → ℂ → ℝ} {a : ℂ} {r R K : ℝ}
    (hrR : r < R) (hK : 0 ≤ K)
    (hf : ∀ᶠ i in l, MemLp (f i) 2 (volume.restrict (ball a R)))
    (hLip : ∀ᶠ i in l, LipschitzOnWith (NNReal.mk K hK) (f i) (ball a R))
    (hlim : Tendsto (fun i ↦ eLpNorm (f i) 2 (volume.restrict (ball a R))) l (𝓝 0)) :
    TendstoUniformlyOn f 0 l (closedBall a r) := by
  let weakJetC2BallFinite : IsFiniteMeasure (volume.restrict (ball a R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top (μ := volume) (x := a) (r := R))⟩
  have hI := tendsto_integral_norm_of_L2_zero hf hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let t := min ((R - r) / 2) (ε / (4 * (K + 1)))
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have htR : t + r < R := by have := min_le_left ((R - r) / 2) (ε / (4 * (K + 1))); dsimp only [t]; linarith
  have htK : K * t < ε / 2 := by
    have htle : t ≤ ε / (4 * (K + 1)) := min_le_right _ _
    have hprod : t * (4 * (K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp htle
    nlinarith
  have hvol : 0 < volume.real (ball (0 : ℂ) t) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_ne_top
  have hsmall := hI.eventually (gt_mem_nhds (show 0 < ε / 2 * volume.real (ball (0 : ℂ) t) by positivity))
  filter_upwards [hf, hLip, hsmall] with i hi hLi hIi x hx
  have hsub : closedBall x t ⊆ ball a R :=
    closedBall_subset_ball' (by have := mem_closedBall.mp hx; linarith)
  have hint : IntegrableOn (f i) (ball a R) volume := hi.integrable (by norm_num)
  have hcenter := norm_center_le_average_norm_add_of_lipschitzOnWith ht
    (hint.mono_set (ball_subset_closedBall.trans hsub)) (hLi.mono hsub)
  have hnormle : (∫ y in ball x t, ‖f i y‖) ≤ ∫ y in ball a R, ‖f i y‖ := by
    exact setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun y hy ↦ hsub (ball_subset_closedBall hy))
  rw [Measure.addHaar_real_ball_center volume x t] at hcenter
  have hquot : (∫ y in ball x t, ‖f i y‖) / volume.real (ball (0 : ℂ) t) < ε / 2 :=
    (div_lt_iff₀ hvol).mpr (hnormle.trans_lt hIi)
  change ‖f i x‖ ≤ (∫ y in ball x t, ‖f i y‖) / volume.real (ball (0 : ℂ) t) + K * t at hcenter
  simpa only [Pi.zero_apply, dist_zero_left] using hcenter.trans_lt (by linarith)

private theorem lipschitz_of_first_derivative_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {a : ℂ} {R K : ℝ} (hK : 0 ≤ K)
    (hf : ContDiffOn ℝ ∞ f (ball a R))
    (hb : ∀ x ∈ ball a R, ‖iteratedFDeriv ℝ 1 f x‖ ≤ K) :
    LipschitzOnWith (NNReal.mk K hK) f (ball a R) := by
  apply (convex_ball a R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx ↦ (hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
  intro x hx
  change ‖fderiv ℝ f x‖ ≤ K
  simpa only [norm_iteratedFDeriv_one] using hb x hx

private theorem tendstoUniformlyOn_jets_zero_of_L2_C3
    {α : Type*} {l : Filter α} {f : α → ℂ → ℝ} {a : ℂ} {r R K : ℝ}
    (hrR : r < R) (hK : 0 ≤ K)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) (ball a R))
    (hm : ∀ᶠ i in l, MemLp (f i) 2 (volume.restrict (ball a R)))
    (hb : ∀ᶠ i in l, ∀ k ≤ 3, ∀ x ∈ ball a R, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ K)
    (hlim : Tendsto (fun i ↦ eLpNorm (f i) 2 (volume.restrict (ball a R))) l (𝓝 0)) :
    ∀ k ≤ 2, TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ k (f i)) 0 l (closedBall a r) := by
  have hLips : ∀ᶠ i in l,
      LipschitzOnWith (NNReal.mk K hK) (f i) (ball a R) ∧
      LipschitzOnWith (NNReal.mk K hK) (fderiv ℝ (f i)) (ball a R) ∧
      LipschitzOnWith (NNReal.mk K hK) (fderiv ℝ (fderiv ℝ (f i))) (ball a R) := by
    filter_upwards [hf, hb] with i hi hbi
    have hi1 : ContDiffOn ℝ ∞ (fderiv ℝ (f i)) (ball a R) :=
      hi.fderiv_of_isOpen isOpen_ball (by simp)
    have hi2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (f i))) (ball a R) :=
      hi1.fderiv_of_isOpen isOpen_ball (by simp)
    refine ⟨lipschitz_of_first_derivative_bound hK hi (hbi 1 (by omega)),
      lipschitz_of_first_derivative_bound hK hi1 ?_,
      lipschitz_of_first_derivative_bound hK hi2 ?_⟩
    · intro x hx
      simpa only [norm_iteratedFDeriv_fderiv] using hbi 2 (by omega) x hx
    · intro x hx
      simpa only [norm_iteratedFDeriv_fderiv] using hbi 3 (by omega) x hx
  have h0 (s : ℝ) (hs : s < R) : TendstoUniformlyOn f 0 l (closedBall a s) :=
    tendstoUniformlyOn_zero_of_L2_of_lipschitz hs hK hm (hLips.mono fun _ hi ↦ hi.1) hlim
  have h1 (s : ℝ) (hs : s < R) :
      TendstoUniformlyOn (fun i ↦ fderiv ℝ (f i)) 0 l (closedBall a s) := by
    let t := (s + R) / 2
    have hst : s < t := by dsimp [t]; linarith
    have htR : t < R := by dsimp [t]; linarith
    apply tendstoUniformlyOn_fderiv_zero hst hK _ _ (h0 t htR)
    · filter_upwards [hf] with i hi x hx
      exact (hi.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball htR hx))).differentiableAt (by simp)
    · exact hLips.mono fun _ hi ↦ hi.2.1.mono (closedBall_subset_ball htR)
  have h2 : TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (f i))) 0 l (closedBall a r) := by
    let t := (r + R) / 2
    have hrt : r < t := by dsimp [t]; linarith
    have htR : t < R := by dsimp [t]; linarith
    apply tendstoUniformlyOn_fderiv_zero hrt hK _ _ (h1 t htR)
    · filter_upwards [hf] with i hi x hx
      have hi1 : ContDiffOn ℝ ∞ (fderiv ℝ (f i)) (ball a R) :=
        hi.fderiv_of_isOpen isOpen_ball (by simp)
      exact (hi1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball htR hx))).differentiableAt (by simp)
    · exact hLips.mono fun _ hi ↦ hi.2.2.mono (closedBall_subset_ball htR)
  intro k hk
  interval_cases k
  · simpa only [Metric.tendstoUniformlyOn_iff, Pi.zero_apply, dist_zero_left,
      norm_iteratedFDeriv_zero] using h0 r hrR
  · simpa only [Metric.tendstoUniformlyOn_iff, Pi.zero_apply, dist_zero_left,
      norm_iteratedFDeriv_one] using h1 r hrR
  · have hn (g : ℂ → ℝ) (x : ℂ) :
        ‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖ := by
      rw [show 2 = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    have hh := (Metric.tendstoUniformlyOn_iff (α := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)).mp h2
    have hd (u : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : dist 0 u = ‖u‖ := dist_zero_left u
    simp only [Pi.zero_apply, hd] at hh
    apply Metric.tendstoUniformlyOn_iff.mpr
    simpa only [Pi.zero_apply, dist_zero_left, hn] using hh

/-- Along any filter, L² convergence of smooth scalars with a common genuine
order-six weak-jet bound gives local uniform convergence of their native
iterated Fréchet derivatives through order two. -/
private theorem tendstoUniformlyOn_complex_twoJets
    {α : Type*} {l : Filter α} {a : ℂ} {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B)
    {f : α → ℂ → ℝ} {f0 : ℂ → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (ball a R))
    (hf0 : ContDiffOn ℝ ∞ f0 (ball a R))
    (hj0 : HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 f0 B)
    (hj : ∀ᶠ i in l, HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 (f i) B)
    (hlim : Tendsto (fun i ↦ eLpNorm (f i - f0) 2 (volume.restrict (ball a R))) l (𝓝 0)) :
    ∀ k ≤ 2, TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k f0) l (closedBall a r) := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  obtain ⟨C, hC, hbound⟩ :=
    exists_local_C3_bound_of_hasL2WeakJet_six a R s (hr.trans hrs) hsR
  let g : α → ℂ → ℝ := fun i ↦ f i - f0
  have hgs (i : α) : ContDiffOn ℝ ∞ (g i) (ball a s) :=
    ((hf i).sub hf0).mono (ball_subset_ball hsR.le)
  have hgm : ∀ᶠ i in l, MemLp (g i) 2 (volume.restrict (ball a s)) := by
    filter_upwards [hj] with i hi
    exact (hi.memLp.sub hj0.memLp).mono_measure (Measure.restrict_mono (ball_subset_ball hsR.le) le_rfl)
  have hgsmall : Tendsto (fun i ↦ eLpNorm (g i) 2 (volume.restrict (ball a s))) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le)
    exact Eventually.of_forall fun i ↦ eLpNorm_mono_measure (g i)
      (Measure.restrict_mono (ball_subset_ball hsR.le) le_rfl)
  have hgb : ∀ᶠ i in l, ∀ k ≤ 3, ∀ x ∈ ball a s,
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ 2 * C * B := by
    filter_upwards [hj] with i hi k hk x hx
    have hxR : x ∈ ball a R := ball_subset_ball hsR.le hx
    have hdi : ContDiffAt ℝ k (f i) x :=
      ((hf i).contDiffAt (isOpen_ball.mem_nhds hxR)).of_le (by simp)
    have hd0 : ContDiffAt ℝ k f0 x :=
      (hf0.contDiffAt (isOpen_ball.mem_nhds hxR)).of_le (by simp)
    change ‖iteratedFDeriv ℝ k (f i - f0) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply hdi hd0]
    exact (norm_sub_le _ _).trans ((add_le_add
      (hbound (f i) B (hf i) hi k hk x (ball_subset_closedBall hx))
      (hbound f0 B hf0 hj0 k hk x (ball_subset_closedBall hx))).trans_eq (by ring))
  have hresult := tendstoUniformlyOn_jets_zero_of_L2_C3 hrs
    (by positivity : 0 ≤ 2 * C * B) (Eventually.of_forall hgs) hgm hgb hgsmall
  intro k hk
  have hkresult := Metric.tendstoUniformlyOn_iff.mp (hresult k hk)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hkresult ε hε] with i hi x hx
  have hxR : x ∈ ball a R := closedBall_subset_ball hrR hx
  have hdi : ContDiffAt ℝ k (f i) x :=
    ((hf i).contDiffAt (isOpen_ball.mem_nhds hxR)).of_le (by simp)
  have hd0 : ContDiffAt ℝ k f0 x :=
    (hf0.contDiffAt (isOpen_ball.mem_nhds hxR)).of_le (by simp)
  have hi' : ‖iteratedFDeriv ℝ k (f i - f0) x‖ < ε := by
    simpa only [Pi.zero_apply, dist_zero_left] using hi x hx
  rw [iteratedFDeriv_sub_apply hdi hd0] at hi'
  simpa only [dist_eq_norm, norm_sub_rev] using hi'


private def planeJetIndex : Fin (Module.finrank ℝ Plane) ≃ Fin (Module.finrank ℝ ℂ) :=
  finCongr (by simp [Plane, Complex.finrank_real_complex])

private def planeJetIsometry : Plane ≃ₗᵢ[ℝ] ℂ :=
  (stdOrthonormalBasis ℝ Plane).equiv (stdOrthonormalBasis ℝ ℂ) planeJetIndex

private theorem planeJetIsometry_basis (i : Fin (Module.finrank ℝ ℂ)) :
    planeJetIsometry.symm (stdOrthonormalBasis ℝ ℂ i) =
      stdOrthonormalBasis ℝ Plane (planeJetIndex.symm i) := by
  simp [planeJetIsometry]

private theorem planeJetIsometry_preimage_ball (a : Plane) (R : ℝ) :
    planeJetIsometry.symm ⁻¹' ball a R = ball (planeJetIsometry a) R := by
  ext z
  change dist (planeJetIsometry.symm z) a < R ↔ dist z (planeJetIsometry a) < R
  rw [← planeJetIsometry.isometry.dist_eq (planeJetIsometry.symm z) a,
    planeJetIsometry.apply_symm_apply]

private theorem planeJetIsometry_measurePreserving (a : Plane) (R : ℝ) :
    MeasurePreserving planeJetIsometry.symm
      (volume.restrict (ball (planeJetIsometry a) R)) (volume.restrict (ball a R)) := by
  rw [← planeJetIsometry_preimage_ball]
  exact planeJetIsometry.symm.measurePreserving.restrict_preimage measurableSet_ball

private theorem planeJetIsometry_weakJet {a : Plane} {R B : ℝ} {n : ℕ}
    {u : Plane → ℝ} (hu : HasL2WeakJet ⟨ball a R, isOpen_ball⟩ n u B) :
    HasL2WeakJet ⟨ball (planeJetIsometry a) R, isOpen_ball⟩ n
      (u ∘ planeJetIsometry.symm) B := by
  have hmp := planeJetIsometry_measurePreserving a R
  induction n generalizing u with
  | zero =>
    refine ⟨hu.nonneg, hu.memLp.comp_measurePreserving hmp, ?_⟩
    change eLpNorm (u ∘ planeJetIsometry.symm) 2
      (volume.restrict (ball (planeJetIsometry a) R)) ≤ ENNReal.ofReal B
    rw [eLpNorm_comp_measurePreserving hu.memLp.aestronglyMeasurable hmp]
    exact hu.norm_le
  | succ n ih =>
    have hm := hu.memLp.comp_measurePreserving hmp
    have hn : eLpNorm (u ∘ planeJetIsometry.symm) 2
        (volume.restrict (ball (planeJetIsometry a) R)) ≤ ENNReal.ofReal B := by
      rw [eLpNorm_comp_measurePreserving hu.memLp.aestronglyMeasurable hmp]
      exact hu.norm_le
    obtain ⟨hB, hu, hnu, d, hd, hid⟩ := hu
    refine ⟨hB, hm, hn, fun i ↦ d (planeJetIndex.symm i) ∘ planeJetIsometry.symm,
      fun i ↦ ih (hd (planeJetIndex.symm i)), ?_⟩
    intro i ψ
    let η : TestFunction ⟨ball a R, isOpen_ball⟩ ℝ ⊤ :=
      ⟨(ψ : ℂ → ℝ) ∘ planeJetIsometry, ψ.contDiff.comp planeJetIsometry.contDiff,
        ψ.hasCompactSupport.comp_homeomorph planeJetIsometry.toHomeomorph, by
          intro x hx
          have hx' := ψ.tsupport_subset
            ((tsupport_comp_subset_preimage _ planeJetIsometry.continuous) hx)
          change planeJetIsometry x ∈ ball (planeJetIsometry a) R at hx'
          change x ∈ ball a R
          simpa only [mem_ball, planeJetIsometry.isometry.dist_eq] using hx'⟩
    have hD (x : Plane) :
        fderiv ℝ (η : Plane → ℝ) x (stdOrthonormalBasis ℝ Plane (planeJetIndex.symm i)) =
          fderiv ℝ (ψ : ℂ → ℝ) (planeJetIsometry x) (stdOrthonormalBasis ℝ ℂ i) := by
      change fderiv ℝ ((ψ : ℂ → ℝ) ∘ planeJetIsometry) x _ = _
      have h : fderiv ℝ ((ψ : ℂ → ℝ) ∘ planeJetIsometry) x =
          (fderiv ℝ (ψ : ℂ → ℝ) (planeJetIsometry x)).comp
            planeJetIsometry.toContinuousLinearEquiv.toContinuousLinearMap :=
        planeJetIsometry.toContinuousLinearEquiv.comp_right_fderiv
      rw [h]
      change fderiv ℝ (ψ : ℂ → ℝ) (planeJetIsometry x)
        (planeJetIsometry (stdOrthonormalBasis ℝ Plane (planeJetIndex.symm i))) = _
      rw [← planeJetIsometry_basis, planeJetIsometry.apply_symm_apply]
    have h := hid (planeJetIndex.symm i) η
    simp_rw [hD] at h
    change (∫ x in ball a R,
      u x * fderiv ℝ (ψ : ℂ → ℝ) (planeJetIsometry x) (stdOrthonormalBasis ℝ ℂ i)) =
      -(∫ x in ball a R, d (planeJetIndex.symm i) x * ψ (planeJetIsometry x)) at h
    have hI : MeasurePreserving planeJetIsometry.symm
        (volume : Measure ℂ) (volume : Measure Plane) := planeJetIsometry.symm.measurePreserving
    rw [← hI.setIntegral_preimage_emb planeJetIsometry.symm.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ u x * fderiv ℝ (ψ : ℂ → ℝ) (planeJetIsometry x) (stdOrthonormalBasis ℝ ℂ i))
      (ball a R),
      ← hI.setIntegral_preimage_emb planeJetIsometry.symm.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ d (planeJetIndex.symm i) x * ψ (planeJetIsometry x)) (ball a R)] at h
    change (∫ x in ball (planeJetIsometry a) R,
      u (planeJetIsometry.symm x) * fderiv ℝ (ψ : ℂ → ℝ) x (stdOrthonormalBasis ℝ ℂ i)) =
      -(∫ x in ball (planeJetIsometry a) R, d (planeJetIndex.symm i) (planeJetIsometry.symm x) * ψ x)
    simpa only [planeJetIsometry_preimage_ball, planeJetIsometry.apply_symm_apply,
      Function.comp_apply] using h

/-- Along any filter, L² convergence of smooth scalars on the native model
plane with a common genuine order-six weak-jet bound gives uniform convergence
of their iterated Fréchet derivatives through order two on each smaller closed
ball. The weak jets and the convergence hypothesis use the actual planar volume. -/
theorem tendstoUniformlyOn_twoJets_of_L2_tendsto_uniform_weakJet
    {α : Type*} {l : Filter α} {a : Plane} {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B)
    {f : α → Plane → ℝ} {f0 : Plane → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (ball a R))
    (hf0 : ContDiffOn ℝ ∞ f0 (ball a R))
    (hj0 : HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 f0 B)
    (hj : ∀ᶠ i in l, HasL2WeakJet ⟨ball a R, isOpen_ball⟩ 6 (f i) B)
    (hlim : Tendsto (fun i ↦ eLpNorm (f i - f0) 2 (volume.restrict (ball a R))) l (𝓝 0)) :
    ∀ k ≤ 2, TendstoUniformlyOn
      (fun i ↦ iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k f0) l (closedBall a r) := by
  have hfc (u : Plane → ℝ) (hu : ContDiffOn ℝ ∞ u (ball a R)) :
      ContDiffOn ℝ ∞ (u ∘ planeJetIsometry.symm) (ball (planeJetIsometry a) R) := by
    rw [← planeJetIsometry_preimage_ball]
    exact hu.comp planeJetIsometry.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hjc : ∀ᶠ i in l, HasL2WeakJet ⟨ball (planeJetIsometry a) R, isOpen_ball⟩ 6
      (f i ∘ planeJetIsometry.symm) B := hj.mono fun _ hi ↦ planeJetIsometry_weakJet hi
  have hlimc : Tendsto (fun i ↦ eLpNorm
      (f i ∘ planeJetIsometry.symm - f0 ∘ planeJetIsometry.symm) 2
      (volume.restrict (ball (planeJetIsometry a) R))) l (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [hj] with i hi
    exact (eLpNorm_comp_measurePreserving (hi.memLp.sub hj0.memLp).aestronglyMeasurable
      (planeJetIsometry_measurePreserving a R)).symm
  have hresult := tendstoUniformlyOn_complex_twoJets hr hrR hB
    (fun i ↦ hfc (f i) (hf i)) (hfc f0 hf0) (planeJetIsometry_weakJet hj0) hjc hlimc
  intro k hk
  have hkresult := Metric.tendstoUniformlyOn_iff.mp (hresult k hk)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hkresult ε hε] with i hi x hx
  have hxI : planeJetIsometry x ∈ closedBall (planeJetIsometry a) r := by
    simpa only [mem_closedBall, planeJetIsometry.isometry.dist_eq] using hx
  have hxR : x ∈ ball a R := closedBall_subset_ball hrR hx
  have hxIR : planeJetIsometry x ∈ ball (planeJetIsometry a) R :=
    closedBall_subset_ball hrR hxI
  have hdi : ContDiffAt ℝ k (f i) x :=
    ((hf i).contDiffAt (isOpen_ball.mem_nhds hxR)).of_le (by simp)
  have hd0 : ContDiffAt ℝ k f0 x :=
    (hf0.contDiffAt (isOpen_ball.mem_nhds hxR)).of_le (by simp)
  have hdiC : ContDiffAt ℝ k (f i ∘ planeJetIsometry.symm) (planeJetIsometry x) :=
    ((hfc (f i) (hf i)).contDiffAt (isOpen_ball.mem_nhds hxIR)).of_le (by simp)
  have hd0C : ContDiffAt ℝ k (f0 ∘ planeJetIsometry.symm) (planeJetIsometry x) :=
    ((hfc f0 hf0).contDiffAt (isOpen_ball.mem_nhds hxIR)).of_le (by simp)
  have hi' : ‖iteratedFDeriv ℝ k
      (f i ∘ planeJetIsometry.symm - f0 ∘ planeJetIsometry.symm) (planeJetIsometry x)‖ < ε := by
    rw [iteratedFDeriv_sub_apply hdiC hd0C]
    simpa only [dist_eq_norm, norm_sub_rev] using hi (planeJetIsometry x) hxI
  change ‖iteratedFDeriv ℝ k ((f i - f0) ∘ planeJetIsometry.symm) (planeJetIsometry x)‖ < ε at hi'
  rw [planeJetIsometry.symm.norm_iteratedFDeriv_comp_right,
    planeJetIsometry.symm_apply_apply, iteratedFDeriv_sub_apply hdi hd0] at hi'
  simpa only [dist_eq_norm, norm_sub_rev] using hi'

end CriticalPoint
