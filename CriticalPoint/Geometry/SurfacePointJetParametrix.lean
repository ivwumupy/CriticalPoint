module

public import CriticalPoint.Analysis.PlanarPointJetParametrix
public import CriticalPoint.Geometry.IsothermalCoordinates
public import CriticalPoint.Geometry.IsothermalLaplacian
public import CriticalPoint.Geometry.IsothermalVolume
public import CriticalPoint.Geometry.LaplacianSmoothness
public import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# A point-jet parametrix for the actual surface Laplacian

On the original compact Hausdorff smooth Borel surface, for every smooth metric,
real spectral parameter, point, scalar coefficient, and tangent vector there are
real functions `F,r` with `F` integrable and `r` in native L² for the original
Riemannian volume. Both functions are smooth away from the prescribed point,
and every globally smooth real test satisfies, with genuine integrability,

`∫ F * (-Δ_g f - lam*f) = a*f(p) + mvfderiv model f p b + ∫ r*f`.

The metric bundle is literally `⟨g.toRiemannianMetric⟩`; the operator is the
production Levi-Civita trace Laplacian. No inverse, Green identity, coordinate
operator, or alternative measure is assumed. This is the singular input for
the subsequent reduced-resolvent construction of a point-jet Green representative.

Choose a genuine isothermal chart and an outer compact smooth cutoff equal to
one on an inner ball. Its product with `exp(2σ)` extends the local potential
`lam * exp(2σ)` smoothly to the plane. Apply the proved corrected planar
parametrix inside the inner ball. Pull its scalar back to the chart source and
extend by zero; do the same to `exp(-2σ)` times its remainder. Compact planar
supports give smooth zero extensions away from the pole. The actual chart
volume formula, with bounded compact extensions of the density and its
reciprocal, proves L¹ and L² membership. Multiplying each pulled-back test by
the outer cutoff preserves its germ on both parametrix supports. The original
isothermal Laplacian identity cancels the volume density, and the genuine
chart differential transports the prescribed tangent jet.

Source: Gu–Yau, `critical-points.pdf`, p.2 (Uhlenbeck genericity) and §5.1,
p.16 (the isothermal metric); Uhlenbeck (1976), p.1063 and Proposition 2.10,
pp.1067–1069 (value and derivative Green representations). The construction
uses the proved planar kernel and geometric transformation theorems, without
assuming the Green properties stated without proof in that source.
-/

public section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

local notation "ℂm" => 𝓘(ℝ, ℂ)
local notation "ℝm" => 𝓘(ℝ, ℝ)

private theorem cutoff_mul_smooth {U : Set ℂ} (hU : IsOpen U)
    {η f : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (fun z ↦ η z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hη.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hz))
  · have hzero : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h ↦ hz (hs h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with w hw
    simp only [Pi.zero_apply] at hw
    simp only [hw, zero_mul]

variable {M : Type*} [TopologicalSpace M]

private def surfaceExtend (c : OpenPartialHomeomorph M ℂ) (φ : ℂ → ℝ) : M → ℝ :=
  c.source.indicator (φ ∘ c)

private theorem surfaceExtend_apply (c : OpenPartialHomeomorph M ℂ)
    (φ : ℂ → ℝ) {x : M} (hx : x ∈ c.source) :
    surfaceExtend c φ x = φ (c x) := indicator_of_mem hx _

private theorem surfaceExtend_symm (c : OpenPartialHomeomorph M ℂ)
    (φ : ℂ → ℝ) {z : ℂ} (hz : z ∈ c.target) :
    surfaceExtend c φ (c.symm z) = φ z := by
  rw [surfaceExtend_apply c φ (c.map_target hz), c.right_inv hz]

private theorem surfaceExtend_zero (c : OpenPartialHomeomorph M ℂ)
    (φ : ℂ → ℝ) {x : M} (hx : x ∉ c.source) :
    surfaceExtend c φ x = 0 := indicator_of_notMem hx _

variable [ChartedSpace Plane M] [T2Space M]

private theorem surfaceExtend_smoothOff (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source) (p : M) (hp : p ∈ c.source)
    (φ : ℂ → ℝ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ c.target)
    (hφ : ContDiffOn ℝ ∞ φ (c.target \ {c p})) :
    ContMDiffOn model ℝm ∞ (surfaceExtend c φ) ({p}ᶜ) := by
  let K : Set M := c.symm '' tsupport φ
  have hK : IsCompact K :=
    hφc.image_of_continuousOn (c.symm.continuousOn.mono hφs)
  have hKs : K ⊆ c.source := by
    rintro x ⟨z, hz, rfl⟩
    exact c.map_target (hφs hz)
  have hzero (x : M) (hx : x ∉ K) : surfaceExtend c φ x = 0 := by
    by_cases hs : x ∈ c.source
    · rw [surfaceExtend_apply c φ hs]
      by_contra hn
      exact hx ⟨c x, subset_tsupport φ hn, c.left_inv hs⟩
    · exact surfaceExtend_zero c φ hs
  intro x hxp
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hx : x ∈ c.source
  · have hcx : c x ∈ c.target \ {c p} := by
      refine ⟨c.map_source hx, ?_⟩
      intro he
      exact hxp (c.injOn hx hp he)
    have hφx : ContMDiffAt ℂm ℝm ∞ φ (c x) :=
      (hφ.contDiffAt ((c.open_target.inter isClosed_singleton.isOpen_compl).mem_nhds hcx)).contMDiffAt
    apply (hφx.comp x (hc.contMDiffAt (c.open_source.mem_nhds hx))).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact surfaceExtend_apply c φ hy
  · apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun h ↦ hx (hKs h))] with y hy
    exact hzero y hy

omit [T2Space M] in
private theorem chart_pointJet (c : OpenPartialHomeomorph M ℂ)
    (hc : ContMDiffOn model ℂm ∞ c c.source)
    (hci : ContMDiffOn ℂm model ∞ c.symm c.target)
    (p : M) (hp : p ∈ c.source) (b : TangentSpace model p)
    (f : M → ℝ) (hf : ContMDiff model ℝm ∞ f) :
    fderiv ℝ (f ∘ c.symm) (c p)
      ((NormedSpace.fromTangentSpace (c p)) (mfderiv model ℂm c p b)) =
        mvfderiv model f p b := by
  have hfd : MDifferentiableAt ℂm ℝm (f ∘ c.symm) (c p) :=
    ((hf.contMDiffAt).comp (c p)
      (hci.contMDiffAt (c.open_target.mem_nhds (c.map_source hp)))).mdifferentiableAt (by simp)
  have hcd := (hc.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : (f ∘ c.symm) ∘ c =ᶠ[𝓝 p] f := by
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    simp only [Function.comp_apply, c.left_inv hy]
  have hd := mvfderiv_comp (I := ℂm) (I' := model) p hfd hcd
  rw [mvfderiv_eq_fderiv] at hd
  have he' : mvfderiv model ((f ∘ c.symm) ∘ c) p = mvfderiv model f p := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext v
    rfl
  rw [he'] at hd
  exact (congrArg (fun A ↦ A b) hd).symm

variable [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The actual surface operator admits an L¹ point-jet parametrix with an L²
remainder, both smooth off the prescribed point. -/
theorem exists_surface_pointJet_parametrix (g : SmoothMetric M) (lam : ℝ)
    (p : M) (a : ℝ) (b : TangentSpace model p) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ F r : M → ℝ,
      Integrable F (riemannianVolume g) ∧ MemLp r 2 (riemannianVolume g) ∧
      ContMDiffOn model ℝm ∞ F ({p}ᶜ) ∧ ContMDiffOn model ℝm ∞ r ({p}ᶜ) ∧
      ∀ f : M → ℝ, ContMDiff model ℝm ∞ f →
        Integrable (fun x ↦ F x * (-laplacian f x - lam * f x)) (riemannianVolume g) ∧
        Integrable (fun x ↦ r x * f x) (riemannianVolume g) ∧
        (∫ x, F x * (-laplacian f x - lam * f x) ∂riemannianVolume g) =
          a * f p + mvfderiv model f p b + ∫ x, r x * f x ∂riemannianVolume g := by
  classical
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, σ, hp, hc, hci, hσ, hmetric⟩ := exists_isothermal_coordinates g p
  let z₀ := c p
  have hz₀ : z₀ ∈ c.target := c.map_source hp
  obtain ⟨d, hd, hdt⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds hz₀)
  let η : ContDiffBump z₀ :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  let O := Metric.ball z₀ η.rIn
  have hzO : z₀ ∈ O := Metric.mem_ball_self η.rIn_pos
  have hηt : tsupport (η : ℂ → ℝ) ⊆ c.target := by
    rw [η.tsupport_eq]
    exact hdt
  have hOt : O ⊆ c.target := by
    intro z hz
    exact hdt (Metric.closedBall_subset_closedBall (le_of_lt η.rIn_lt_rOut)
      (Metric.ball_subset_closedBall hz))
  have hηone (z : ℂ) (hz : z ∈ O) : η z = 1 :=
    η.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hηgerm (z : ℂ) (hz : z ∈ O) : (η : ℂ → ℝ) =ᶠ[𝓝 z] fun _ ↦ 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact hηone w hw
  let ρ : ℂ → ℝ := fun z ↦ Real.exp (2 * σ z)
  let κ : ℂ → ℝ := fun z ↦ Real.exp (-(2 * σ z))
  have hρ : ContDiffOn ℝ ∞ ρ c.target := (contDiffOn_const.mul hσ).exp
  have hκ : ContDiffOn ℝ ∞ κ c.target := (contDiffOn_const.mul hσ).neg.exp
  have hρκ (z : ℂ) : ρ z * κ z = 1 := by
    simp only [ρ, κ, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let W : ℂ → ℝ := fun z ↦ η z * ρ z
  let K : ℂ → ℝ := fun z ↦ η z * κ z
  have hW : ContDiff ℝ ∞ W := cutoff_mul_smooth c.open_target η.contDiff hηt hρ
  have hK : ContDiff ℝ ∞ K := cutoff_mul_smooth c.open_target η.contDiff hηt hκ
  have hWc : HasCompactSupport W := η.hasCompactSupport.mul_right
  have hKc : HasCompactSupport K := η.hasCompactSupport.mul_right
  let V : ℂ → ℝ := fun z ↦ lam * W z
  have hV : ContDiff ℝ ∞ V := contDiff_const.mul hW
  let β : ℂ := (NormedSpace.fromTangentSpace z₀) (mfderiv model ℂm c p b)
  obtain ⟨F₀, r₀, hFc, hFs, hrc, hrs, hFint, hr2, hFsm, hrsm, htest⟩ :=
    exists_planar_pointJet_parametrix hV z₀ a β Metric.isOpen_ball hzO
  have hFzero (z : ℂ) (hz : z ∉ O) : F₀ z = 0 := by
    by_contra hn
    exact hz (hFs (subset_tsupport F₀ hn))
  have hrzero (z : ℂ) (hz : z ∉ O) : r₀ z = 0 := by
    by_contra hn
    exact hz (hrs (subset_tsupport r₀ hn))
  let F : M → ℝ := surfaceExtend c F₀
  let r : M → ℝ := surfaceExtend c (fun z ↦ κ z * r₀ z)
  have hF : ContMDiffOn model ℝm ∞ F ({p}ᶜ) :=
    surfaceExtend_smoothOff c hc p hp F₀ hFc (hFs.trans hOt)
      (hFsm.mono (sdiff_subset_compl _ _))
  have hr : ContMDiffOn model ℝm ∞ r ({p}ᶜ) :=
    surfaceExtend_smoothOff c hc p hp _ hrc.mul_left
      (tsupport_mul_subset_right.trans (hrs.trans hOt))
      ((hκ.mono sdiff_subset).mul (hrsm.mono (sdiff_subset_compl _ _)))
  have hFm : StronglyMeasurable F :=
    hF.continuousOn.stronglyMeasurable_of_countable_compl (by simp)
  have hrm : StronglyMeasurable r :=
    hr.continuousOn.stronglyMeasurable_of_countable_compl (by simp)
  have hFsupp : Function.support F ⊆ c.source := by
    intro x hx
    by_contra hn
    exact hx (surfaceExtend_zero c F₀ hn)
  have hrsupp : Function.support r ⊆ c.source := by
    intro x hx
    by_contra hn
    exact hx (surfaceExtend_zero c _ hn)
  have transfer_integrable (H : M → ℝ)
      (hH : AEStronglyMeasurable H (riemannianVolume g))
      (hs : Function.support H ⊆ c.source) (v : ℂ → ℝ) (hv : Integrable v)
      (he : ∀ z ∈ c.target, ρ z * H (c.symm z) = v z) :
      Integrable H (riemannianVolume g) := by
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    apply (integrableOn_riemannianVolume_isothermal_iff g c σ hσ hc hci hmetric H
      hH.restrict).mpr
    apply hv.integrableOn.congr
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with z hz
    exact (he z hz).symm
  have hFi : Integrable F (riemannianVolume g) := by
    apply transfer_integrable F hFm.aestronglyMeasurable hFsupp (fun z ↦ W z * F₀ z)
      (hFint.mul_of_top_right (hW.continuous.memLp_of_hasCompactSupport hWc))
    intro z hz
    rw [show F (c.symm z) = F₀ z from surfaceExtend_symm c F₀ hz]
    by_cases hzO : z ∈ O
    · simp only [W, hηone z hzO, one_mul]
    · rw [hFzero z hzO, mul_zero, mul_zero]
  have hri : MemLp r 2 (riemannianVolume g) := by
    apply (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).mpr
    have hsq : Integrable (fun z ↦ r₀ z ^ 2) :=
      (memLp_two_iff_integrable_sq hr2.aestronglyMeasurable).mp hr2
    have hsqSupp : Function.support (fun x ↦ r x ^ 2) ⊆ c.source := by
      intro x hx
      apply hrsupp
      intro hh
      exact hx (by simp only [hh, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    apply transfer_integrable (fun x ↦ r x ^ 2) (hrm.pow 2).aestronglyMeasurable hsqSupp
      (fun z ↦ K z * r₀ z ^ 2)
      (hsq.mul_of_top_right (hK.continuous.memLp_of_hasCompactSupport hKc))
    intro z hz
    rw [show r (c.symm z) = κ z * r₀ z from surfaceExtend_symm c _ hz]
    by_cases hzO : z ∈ O
    · simp only [K, hηone z hzO, one_mul]
      calc
        ρ z * (κ z * r₀ z) ^ 2 = (ρ z * κ z) * (κ z * r₀ z ^ 2) := by ring
        _ = κ z * r₀ z ^ 2 := by rw [hρκ, one_mul]
    · simp only [hrzero z hzO, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨F, r, hFi, hri, hF, hr, ?_⟩
  intro f hf
  let ψ : ℂ → ℝ := fun z ↦ η z * f (c.symm z)
  have hfc : ContMDiffOn ℂm ℝm ∞ (f ∘ c.symm) c.target :=
    hf.contMDiffOn.comp hci (fun _ hz ↦ c.map_target hz)
  have hψ : ContDiff ℝ ∞ ψ :=
    cutoff_mul_smooth c.open_target η.contDiff hηt
      (contMDiffOn_iff_contDiffOn.mp hfc)
  have hψc : HasCompactSupport ψ := η.hasCompactSupport.mul_right
  have hψgerm (z : ℂ) (hz : z ∈ O) : ψ =ᶠ[𝓝 z] f ∘ c.symm := by
    filter_upwards [hηgerm z hz] with w hw
    simp only [ψ, hw, one_mul, Function.comp_apply]
  have hψeq (z : ℂ) (hz : z ∈ O) : ψ z = f (c.symm z) :=
    (hψgerm z hz).eq_of_nhds
  have hψlap (z : ℂ) (hz : z ∈ O) :
      Laplacian.laplacian ψ z = ρ z * laplacian f (c.symm z) := by
    rw [(InnerProductSpace.laplacian_congr_nhds (hψgerm z hz)).eq_of_nhds]
    exact laplacian_isothermal_pullback g c σ hc hci hσ hmetric f hf (hOt hz)
  have hψp : ψ z₀ = f p := by rw [hψeq z₀ hzO, c.left_inv hp]
  have hψd : fderiv ℝ ψ z₀ β = mvfderiv model f p b := by
    rw [(hψgerm z₀ hzO).fderiv_eq]
    exact chart_pointJet c hc hci p hp b f hf
  obtain ⟨_, _, htestψ⟩ := htest ψ hψ hψc
  have hH : Continuous (fun x ↦ -laplacian f x - lam * f x) :=
    (laplacian_contMDiff f hf).continuous.neg.sub (continuous_const.mul hf.continuous)
  have hFHi : Integrable (fun x ↦ F x * (-laplacian f x - lam * f x))
      (riemannianVolume g) :=
    hFi.mul_of_top_left (hH.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hrfi : Integrable (fun x ↦ r x * f x) (riemannianVolume g) :=
    hri.integrable_mul
      (hf.continuous.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _))
  have transfer_integral (H : M → ℝ)
      (hH : AEStronglyMeasurable H (riemannianVolume g))
      (hs : ∀ x ∉ c.source, H x = 0) (v : ℂ → ℝ)
      (ht : ∀ z ∉ c.target, v z = 0)
      (he : ∀ z ∈ c.target, ρ z * H (c.symm z) = v z) :
      (∫ x, H x ∂riemannianVolume g) = ∫ z, v z := by
    calc
      _ = ∫ x in c.source, H x ∂riemannianVolume g :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
      _ = ∫ z in c.target, ρ z * H (c.symm z) :=
        integral_riemannianVolume_isothermal g c σ hσ hc hci hmetric H hH.restrict
      _ = ∫ z in c.target, v z := setIntegral_congr_fun c.open_target.measurableSet he
      _ = ∫ z, v z := setIntegral_eq_integral_of_forall_compl_eq_zero ht
  have hleft : (∫ x, F x * (-laplacian f x - lam * f x) ∂riemannianVolume g) =
      ∫ z, F₀ z * (-Laplacian.laplacian ψ z - V z * ψ z) := by
    apply transfer_integral _ hFHi.aestronglyMeasurable
    · intro x hx
      rw [show F x = 0 from surfaceExtend_zero c F₀ hx, zero_mul]
    · intro z hz
      rw [hFzero z (fun h ↦ hz (hOt h)), zero_mul]
    · intro z hz
      rw [show F (c.symm z) = F₀ z from surfaceExtend_symm c F₀ hz]
      by_cases hzO : z ∈ O
      · rw [hψlap z hzO, hψeq z hzO]
        simp only [V, W, hηone z hzO, one_mul]
        ring
      · simp only [hFzero z hzO, zero_mul, mul_zero]
  have hright : (∫ x, r x * f x ∂riemannianVolume g) = ∫ z, r₀ z * ψ z := by
    apply transfer_integral _ hrfi.aestronglyMeasurable
    · intro x hx
      rw [show r x = 0 from surfaceExtend_zero c _ hx, zero_mul]
    · intro z hz
      rw [hrzero z (fun h ↦ hz (hOt h)), zero_mul]
    · intro z hz
      rw [show r (c.symm z) = κ z * r₀ z from surfaceExtend_symm c _ hz]
      by_cases hzO : z ∈ O
      · rw [hψeq z hzO]
        calc
          ρ z * (κ z * r₀ z * f (c.symm z)) =
              (ρ z * κ z) * (r₀ z * f (c.symm z)) := by ring
          _ = r₀ z * f (c.symm z) := by rw [hρκ, one_mul]
      · simp only [hrzero z hzO, zero_mul, mul_zero]
  refine ⟨hFHi, hrfi, ?_⟩
  rw [hleft, hright, htestψ, hψp, hψd]

end CriticalPoint
