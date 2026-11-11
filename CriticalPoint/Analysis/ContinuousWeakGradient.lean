module

public import CriticalPoint.Analysis.WeakGradientConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Classical derivatives from a continuous actual weak gradient

Let the original real function `u` and planar field `G` be continuous on an
open subset of the complex plane. If their genuine constant-direction smooth
compact-test identities hold on that domain, then `u` has classical real
Frechet derivative `toDual (G x)` at every domain point. No global integrability,
assumed regularity, representative or mollification premise is required.

Choose a bounded ball whose closure lies inside the original open domain.
Continuity supplies integrability there, and genuine tests on the ball extend
to original-domain tests with both integrands supported in the ball. The proved
weak-gradient convolution theorem identifies the actual derivatives of the
zero-extended scalar mollifications with the Riesz duals of the mollified
original vector field. Native normalized-bump approximate-identity convergence
holds jointly in the kernel index and the nearby evaluation point. Continuity
of the original gradient turns this into uniform derivative convergence at
the chosen point, while scalar convolution converges to the original continuous
function nearby. The native derivative-limit theorem concludes the claimed
classical derivative. All integral restrictions and approximations preserve
the original functions, tests and Lebesgue volume.

Role/source: the local weak-to-classical step in the smooth limiting-projection
bootstrap following Gu–Yau, `critical-points.pdf`, Theorem 5.4. This is standard
first-order C0 distributional regularity, separate from harmonic and elliptic
regularity and from constructing sequence-derived projection data.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology Convolution

namespace CriticalPoint

private lemma weakC0_setIntegral_eq {Ω S : Set ℂ} (hΩ : MeasurableSet Ω)
    (hS : MeasurableSet S) (hSub : S ⊆ Ω) (F : ℂ → ℝ)
    (hF : ∀ z ∉ S, F z = 0) :
    (∫ z in Ω, F z) = ∫ z in S, F z := by
  rw [← integral_indicator hΩ, ← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ S
    · simp [hz, hSub hz]
    · by_cases hzΩ : z ∈ Ω <;> simp [hz, hzΩ, hF z hz]

private lemma weakC0_restrict {Ω S : TopologicalSpace.Opens ℂ} {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hSub : (S : Set ℂ) ⊆ Ω)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set ℂ), u z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
        -(∫ z in (Ω : Set ℂ), inner ℝ (G z) v * ψ z)) :
    ∀ (v : ℂ) (ψ : TestFunction S ℝ ⊤),
      (∫ z in (S : Set ℂ), u z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
        -(∫ z in (S : Set ℂ), inner ℝ (G z) v * ψ z) := by
  intro v ψ
  let ψΩ : TestFunction Ω ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hSub⟩
  have hp := hgrad v ψΩ
  change (∫ z in (Ω : Set ℂ), u z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
    -(∫ z in (Ω : Set ℂ), inner ℝ (G z) v * ψ z) at hp
  have hd (z : ℂ) (hz : z ∉ (S : Set ℂ)) : fderiv ℝ (ψ : ℂ → ℝ) z = 0 := by
    by_contra hn
    exact hz (ψ.tsupport_subset (support_fderiv_subset ℝ hn))
  have hz (z : ℂ) (hz : z ∉ (S : Set ℂ)) : ψ z = 0 := by
    by_contra hn
    exact hz (ψ.tsupport_subset (subset_tsupport _ hn))
  rw [weakC0_setIntegral_eq Ω.isOpen.measurableSet S.isOpen.measurableSet hSub
    (fun z ↦ u z * fderiv ℝ (ψ : ℂ → ℝ) z v) (by intro z h; simp [hd z h]),
    weakC0_setIntegral_eq Ω.isOpen.measurableSet S.isOpen.measurableSet hSub
    (fun z ↦ inner ℝ (G z) v * ψ z) (by intro z h; simp [hz z h])] at hp
  exact hp

private lemma weakC0_mollifier_joint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℂ → F} {φ : ℕ → ContDiffBump (0 : ℂ)} {x : ℂ}
    (hf : AEStronglyMeasurable f volume) (hfx : ContinuousAt f x)
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℂ ↦ ((φ p.1).normed volume ⋆[lsmul ℝ ℝ, volume] f) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right (hφ.comp tendsto_fst)
    (Eventually.of_forall fun _ ↦ hf) (hfx.tendsto.comp tendsto_snd) tendsto_snd

private lemma weakC0_indicator_cont {F : Type*} [Zero F] [TopologicalSpace F]
    {Ω : TopologicalSpace.Opens ℂ} {f : ℂ → F} {x : ℂ}
    (hf : ContinuousOn f (Ω : Set ℂ)) (hx : x ∈ Ω) :
    ContinuousAt ((Ω : Set ℂ).indicator f) x := by
  apply (hf.continuousAt (Ω.isOpen.mem_nhds hx)).congr
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  exact (indicator_of_mem hy f).symm

/-- A continuous actual weak gradient is the classical derivative at every
point of its open domain. -/
public theorem hasFDerivAt_of_continuous_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : ContinuousOn u (Ω : Set ℂ)) (hG : ContinuousOn G (Ω : Set ℂ))
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set ℂ), u z * fderiv ℝ (ψ : ℂ → ℝ) z v) =
        -(∫ z in (Ω : Set ℂ), inner ℝ (G z) v * ψ z))
    {x : ℂ} (hx : x ∈ Ω) :
    HasFDerivAt u (InnerProductSpace.toDual ℝ ℂ (G x)) x := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hcU : closedBall x (2 * r) ⊆ (Ω : Set ℂ) := by
    apply Subset.trans _ hRU
    exact closedBall_subset_ball (by dsimp only [r]; linarith)
  let S : TopologicalSpace.Opens ℂ := ⟨ball x (2 * r), isOpen_ball⟩
  have hSU : (S : Set ℂ) ⊆ Ω := ball_subset_closedBall.trans hcU
  have huS : IntegrableOn u (S : Set ℂ) volume :=
    ((hu.mono hcU).integrableOn_compact (isCompact_closedBall x (2 * r))).mono_set
      ball_subset_closedBall
  have hGS : IntegrableOn G (S : Set ℂ) volume :=
    ((hG.mono hcU).integrableOn_compact (isCompact_closedBall x (2 * r))).mono_set
      ball_subset_closedBall
  let u0 : ℂ → ℝ := (S : Set ℂ).indicator u
  let G0 : ℂ → ℂ := (S : Set ℂ).indicator G
  have hu0 : Integrable u0 volume := huS.integrable_indicator S.isOpen.measurableSet
  have hG0 : Integrable G0 volume := hGS.integrable_indicator S.isOpen.measurableSet
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n ↦
    ⟨(r / ((n : ℝ) + 1)) / 2, r / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    simpa only [φ, div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  have hφr (n : ℕ) : (φ n).rOut ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let fn : ℕ → ℂ → ℝ := fun n ↦ u0 ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume
  let gn : ℕ → ℂ → (ℂ →L[ℝ] ℝ) := fun n y ↦
    InnerProductSpace.toDual ℝ ℂ (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] G0) y)
  have hMargin (y : ℂ) (hy : y ∈ ball x r) (n : ℕ) :
      closedBall y (φ n).rOut ⊆ (S : Set ℂ) := by
    intro z hz
    change dist y x < r at hy
    change dist z x < 2 * r
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ ≤ (φ n).rOut + dist y x := add_le_add hz le_rfl
      _ ≤ r + dist y x := add_le_add (hφr n) le_rfl
      _ < 2 * r := by linarith [hy]
  have hderiv (n : ℕ) (y : ℂ) (hy : y ∈ ball x r) : HasFDerivAt (fn n) (gn n y) y :=
    hasFDerivAt_convolution_of_weak_gradient huS hGS (weakC0_restrict hSU hgrad)
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed
      (by simpa only using ((φ n).tsupport_normed_eq (μ := volume)).le)
      (hMargin y hy n)
  have hSx : x ∈ S := by change dist x x < 2 * r; simpa using mul_pos two_pos hr
  have hGx : ContinuousAt G0 x := weakC0_indicator_cont (hG.mono hSU) hSx
  have hjoint := weakC0_mollifier_joint hG0.aestronglyMeasurable hGx hφ
  have hdual : Continuous (InnerProductSpace.toDual ℝ ℂ : ℂ → (ℂ →L[ℝ] ℝ)) :=
    (InnerProductSpace.toDual ℝ ℂ).continuous
  have hJointD : Tendsto (fun p : ℕ × ℂ ↦ gn p.1 p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (InnerProductSpace.toDual ℝ ℂ (G x))) := by
    convert (hdual.tendsto (G0 x)).comp hjoint using 1
    · ext p
      rfl
    · simp only [G0, indicator_of_mem hSx]
  have hBaseD : Tendsto (fun p : ℕ × ℂ ↦ InnerProductSpace.toDual ℝ ℂ (G p.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (InnerProductSpace.toDual ℝ ℂ (G x))) :=
    ((hdual.tendsto _).comp (hG.continuousAt (Ω.isOpen.mem_nhds hx))).comp tendsto_snd
  have hUniform : TendstoUniformlyOnFilter gn (fun y ↦ InnerProductSpace.toDual ℝ ℂ (G y))
      atTop (𝓝 x) := by
    rw [Metric.tendstoUniformlyOnFilter_iff]
    have hd := hBaseD.dist hJointD
    simp only [dist_self] at hd
    intro ε hε
    exact hd.eventually (gt_mem_nhds hε)
  apply hasFDerivAt_of_tendstoUniformlyOnFilter hUniform
  · have hball : ball x r ∈ 𝓝 x := ball_mem_nhds x hr
    filter_upwards [tendsto_snd.eventually hball] with p hp
    exact hderiv p.1 p.2 hp
  · filter_upwards [ball_mem_nhds x hr] with y hy
    have hyS : y ∈ S := by
      change dist y x < 2 * r
      exact (show dist y x < r from hy).trans (by linarith)
    have hcont : ContinuousAt u0 y := weakC0_indicator_cont (hu.mono hSU) hyS
    have hscalar := ContDiffBump.convolution_tendsto_right hφ
      (Eventually.of_forall fun _ ↦ hu0.aestronglyMeasurable)
      (hcont.tendsto.comp tendsto_snd) (tendsto_const_nhds (x := y))
    have hcomm (n : ℕ) : fn n = (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] u0 :=
      convolution_symm (lsmul ℝ ℝ) (by ext; simp)
    simpa only [hcomm, u0, indicator_of_mem hyS] using hscalar

end CriticalPoint
