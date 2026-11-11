module

public import CriticalPoint.Asymptotics.WavelengthEnergyUpperBound
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! First-order convergence of rescaled energy from second-order wavelength jets in §6.2. -/

public section
open Filter Metric
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- At each fixed point, convergence of the value, differential and second
differential implies convergence of the energy and its first differential. -/
theorem rescaledEnergy_jet_tendsto {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (x : Plane) (hU : ContDiffAt ℝ 2 U x)
    (hu : Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hDu : Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hDDu : Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun y ↦ U y ^ 2 + ‖fderiv ℝ U y‖ ^ 2
    Tendsto (fun j ↦ s.rescaledEnergy (φ j) x) atTop (𝓝 (E x)) ∧
    Tendsto (fun j ↦ fderiv ℝ (s.rescaledEnergy (φ j)) x) atTop (𝓝 (fderiv ℝ E x)) := by
  let V := s.rescaled ∘ φ
  let r := s.ρ ∘ φ
  have hx : x ∈ closedBall (0 : Plane) ‖x‖ := by simp
  have hr : Tendsto (fun j ↦ r j x) atTop (𝓝 1) := ((s.factor_limit ‖x‖).tendsto_at hx).comp hφ
  have hdr : Tendsto (fun j ↦ fderiv ℝ (r j) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (((s.factor_jet_limit ‖x‖ 1 (by decide)).tendsto_at hx).comp hφ).norm
    simpa only [Function.comp_apply, norm_iteratedFDeriv_one, norm_zero, r] using h
  let J := ℝ × (Plane →L[ℝ] ℝ) × ℝ
  let F : J → ℝ := fun p ↦ p.1 ^ 2 + ‖p.2.1‖ ^ 2 / p.2.2
  let jv (j : ℕ) (y : Plane) : J := (V j y, fderiv ℝ (V j) y, r j y)
  let ju (y : Plane) : J := (U y, fderiv ℝ U y, 1)
  let Lj (j : ℕ) := (fderiv ℝ (V j) x).prod
    ((fderiv ℝ (fderiv ℝ (V j)) x).prod (fderiv ℝ (r j) x))
  let L := (fderiv ℝ U x).prod ((fderiv ℝ (fderiv ℝ U) x).prod (0 : Plane →L[ℝ] ℝ))
  have hF (p : J) (hp : p.2.2 ≠ 0) : ContDiffAt ℝ 2 F p := by
    let I := (InnerProductSpace.toDual ℝ Plane).symm
    have hG : ContDiff ℝ 2 (fun q : J ↦ I q.2.1) :=
      I.toContinuousLinearEquiv.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hnorm := hG.norm_sq ℝ
    simpa only [F, LinearIsometryEquiv.norm_map, Pi.div_apply, Function.comp_apply] using
      (contDiffAt_fst.pow 2).add (hnorm.contDiffAt.div (contDiffAt_snd.comp p contDiffAt_snd) hp)
  have hval : Tendsto (fun j ↦ jv j x) atTop (𝓝 (ju x)) :=
    hu.prodMk_nhds (hDu.prodMk_nhds hr)
  have hL : Tendsto Lj atTop (𝓝 L) := by
    let A : ((Plane →L[ℝ] Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) ≃ₗᵢ[ℝ] _ :=
      ContinuousLinearMap.prodₗᵢ ℝ
    let B : ((Plane →L[ℝ] ℝ) × (Plane →L[ℝ] (Plane →L[ℝ] ℝ) × ℝ)) ≃ₗᵢ[ℝ] _ :=
      ContinuousLinearMap.prodₗᵢ ℝ
    exact (B.continuous.tendsto _).comp
      (hDu.prodMk_nhds ((A.continuous.tendsto _).comp (hDDu.prodMk_nhds hdr)))
  have hdf : Tendsto (fun j ↦ fderiv ℝ F (jv j x)) atTop (𝓝 (fderiv ℝ F (ju x))) :=
    ((hF (ju x) one_ne_zero).continuousAt_fderiv (by norm_num)).tendsto.comp hval
  have hju : HasFDerivAt ju L x :=
    (hU.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      ((hU.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiableAt
        (by simp) |>.hasFDerivAt |>.prodMk (hasFDerivAt_const (1 : ℝ) x))
  have hres : (F ∘ ju) = fun y ↦ U y ^ 2 + ‖fderiv ℝ U y‖ ^ 2 := by
    ext y
    simp [F, ju]
  have hdu := ((hF (ju x) one_ne_zero).differentiableAt (by norm_num)).hasFDerivAt.comp x hju
  refine ⟨?_, ?_⟩
  · have h := ((hF (ju x) one_ne_zero).continuousAt.tendsto.comp hval)
    simpa only [Function.comp_def, F, jv, ju, div_one, V, r, rescaledEnergy] using h
  · rw [← hres, hdu.fderiv]
    apply ((continuous_fst.clm_comp continuous_snd).tendsto _ |>.comp (hdf.prodMk_nhds hL)).congr'
    filter_upwards [hφ.eventually (s.domains ‖x‖)] with j hj
    have hx' := hj hx
    have hv : ContDiffAt ℝ ∞ (V j) x := by
      let : Bundle.RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
      apply (contDiffAt_const (c := s.scale (φ j))).mul
      exact (((s.eigen (φ j)).1.comp_contMDiffOn (s.chart (φ j)).contMDiffOn).contDiffOn x hx').contDiffAt
        ((s.chart (φ j)).open_source.mem_nhds hx')
    have hρ := ((s.factor_smooth (φ j) x hx').contDiffAt ((s.chart (φ j)).open_source.mem_nhds hx'))
    have hjv : HasFDerivAt (jv j) (Lj j) x := (hv.differentiableAt (by simp)).hasFDerivAt.prodMk
      (((hv.fderiv_right (by simp : 1 + 1 ≤ (∞ : WithTop ℕ∞))).differentiableAt (by simp)).hasFDerivAt.prodMk
        (hρ.differentiableAt (by simp)).hasFDerivAt)
    exact (((hF (jv j x) (s.factor_pos (φ j) x).ne').differentiableAt
      (by norm_num)).hasFDerivAt.comp x hjv).fderiv.symm

end CriticalPoint.SphereWavelengthSequence
