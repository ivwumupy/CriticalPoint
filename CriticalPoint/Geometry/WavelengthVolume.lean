module

public import CriticalPoint.Geometry.IsothermalVolume
public import CriticalPoint.Asymptotics.SphereWavelengthSequence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Change of variables on the wavelength disks in §6.1. -/

public section
open Bundle Set MeasureTheory Filter Metric
open scoped ContDiff Manifold

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- On each open subset of a smooth conformal plane chart, its metric factor is
the volume density. Both conclusions allow a function measurable only on the image. -/
theorem integral_and_integrableOn_conformal_plane_chart (g : SmoothMetric M)
    (Φ : PartialDiffeomorph model model Plane M ∞) (q : Plane → ℝ)
    (hq : ContDiffOn ℝ ∞ q Φ.source) (hqpos : ∀ z ∈ Φ.source, 0 < q z)
    (hg : ∀ x ∈ Φ.source, ∀ v w : Plane,
      let D := mfderiv model model Φ x
      let ι := (NormedSpace.fromTangentSpace x).symm
      g.inner (Φ x) (D (ι v)) (D (ι w)) = q x * inner ℝ v w)
    {U : Set Plane} (hU : IsOpen U) (hsub : U ⊆ Φ.source)
    (f : M → ℝ) (hf : AEStronglyMeasurable f ((riemannianVolume g).restrict (Φ '' U))) :
    (∫ x in Φ '' U, f x ∂riemannianVolume g) = (∫ z in U, q z * f (Φ z)) ∧
    (IntegrableOn f (Φ '' U) (riemannianVolume g) ↔ IntegrableOn (fun z ↦ q z * f (Φ z)) U) := by
  let J := Complex.orthonormalBasisOneI.repr
  let e := Φ.toOpenPartialHomeomorph.restrOpen U hU
  let d := J.toHomeomorph.toOpenPartialHomeomorph.trans e
  let c := d.symm
  have he : e.source = U := inter_eq_right.mpr hsub
  have hei : e.target = Φ '' U := by
    rw [← e.image_source_eq_target, he]
    rfl
  have hcs : c.source = Φ '' U := by
    change e.target ∩ e.symm ⁻¹' univ = _
    simpa using hei
  have hct : c.target = J ⁻¹' U := by
    change univ ∩ J ⁻¹' e.source = _
    rw [he, univ_inter]
  have hin {z : ℂ} (hz : z ∈ c.target) : J z ∈ Φ.source :=
    hsub (show z ∈ J ⁻¹' U from hct ▸ hz)
  have hci : ContMDiffOn 𝓘(ℝ, ℂ) model ∞ c.symm c.target := by
    change ContMDiffOn _ _ ∞ (Φ ∘ J) _
    exact Φ.contMDiffOn.comp J.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      (fun _ hz ↦ hin hz)
  have hc : ContMDiffOn model 𝓘(ℝ, ℂ) ∞ c c.source := by
    change ContMDiffOn _ _ ∞ (J.symm ∘ Φ.symm) _
    apply J.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    apply Φ.symm.contMDiffOn.mono
    rw [hcs]
    exact (Φ.toPartialEquiv.mapsTo.image_subset).trans' (image_mono hsub)
  let σ (z : ℂ) := Real.log (q (J z)) / 2
  have hqJ : ContDiffOn ℝ ∞ (q ∘ J) c.target :=
    hq.comp J.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hz ↦ hin hz)
  have hσ : ContDiffOn ℝ ∞ σ c.target :=
    (hqJ.log (fun z hz ↦ (hqpos _ (hin hz)).ne')).div_const _
  have hexp (z : ℂ) (hz : z ∈ c.target) : Real.exp (2 * σ z) = q (J z) := by
    rw [show 2 * σ z = Real.log (q (J z)) by dsimp [σ]; ring]
    exact Real.exp_log (hqpos _ (hin hz))
  have hmetric (z : ℂ) (hz : z ∈ c.target) (v w : ℂ) :
      g.inner (c.symm z)
        (mfderiv 𝓘(ℝ, ℂ) model c.symm z ((NormedSpace.fromTangentSpace z).symm v))
        (mfderiv 𝓘(ℝ, ℂ) model c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
          Real.exp (2 * σ z) * inner ℝ v w := by
    have hx := hin hz
    have hd := (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    change g.inner (Φ (J z)) (mfderiv _ _ (Φ ∘ J) z _) (mfderiv _ _ (Φ ∘ J) z _) = _
    have hJ : HasFDerivAt J J.toContinuousLinearEquiv.toContinuousLinearMap z :=
      J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [mfderiv_comp z hd hJ.hasMFDerivAt.mdifferentiableAt, mfderiv_eq_fderiv, hJ.fderiv]
    exact (hg (J z) hx (J v) (J w)).trans (by rw [hexp z hz, J.inner_map_map])
  have hI := integral_riemannianVolume_isothermal g c σ hσ hc hci hmetric f (hcs.symm ▸ hf)
  have hi := integrableOn_riemannianVolume_isothermal_iff g c σ hσ hc hci hmetric f (hcs.symm ▸ hf)
  have heq : (fun z ↦ Real.exp (2 * σ z) * f (c.symm z)) =ᵐ[volume.restrict c.target]
      (fun z ↦ q (J z) * f (Φ (J z))) := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with z hz
    rw [hexp z hz]
    rfl
  let F := fun x ↦ q x * f (Φ x)
  have hm := J.measurePreserving
  have hemb := J.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hcs] at hI hi
  refine ⟨hI.trans ((integral_congr_ae heq).trans ?_), hi.trans ((integrable_congr heq).trans ?_)⟩
  · rw [hct]
    exact hm.setIntegral_preimage_emb hemb F U
  · rw [hct]
    exact hm.integrableOn_comp_preimage hemb (f := F) (s := U)

/-- For every fixed disk, the change of variables by the normalized wavelength
charts has density `ρ j / lam j` for all sufficiently large indices. -/
theorem SphereWavelengthSequence.eventually_integral_wavelength_disk
    {g : SmoothMetric M} (s : SphereWavelengthSequence g) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ f : M → ℝ, AEStronglyMeasurable f
      ((riemannianVolume g).restrict (s.chart j '' ball 0 R)) →
      (∫ x in s.chart j '' ball 0 R, f x ∂riemannianVolume g) =
        (∫ z in ball 0 R, (s.ρ j z / s.lam j) * f (s.chart j z)) ∧
      (IntegrableOn f (s.chart j '' ball 0 R) (riemannianVolume g) ↔
        IntegrableOn (fun z ↦ (s.ρ j z / s.lam j) * f (s.chart j z)) (ball 0 R)) := by
  filter_upwards [s.metric, s.domains R, s.eigenvalue_limit.eventually_gt_atTop 0]
    with j hj hdom hpos f hf
  exact integral_and_integrableOn_conformal_plane_chart g (s.chart j) _
    ((s.factor_smooth j).div_const _) (fun x _ ↦ div_pos (s.factor_pos j x) hpos) hj
    isOpen_ball (ball_subset_closedBall.trans hdom) f hf

end CriticalPoint
