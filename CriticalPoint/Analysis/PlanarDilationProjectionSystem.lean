module

public import CriticalPoint.Analysis.PlanarDilationWirtingerIdentity
public import CriticalPoint.Analysis.PlanarProjectionCutoffLimit
public import CriticalPoint.Analysis.PlanarCutoffProjectionGradient
import CriticalPoint.Analysis.PlanarLocalWirtinger
import CriticalPoint.Analysis.PlanarCutoffSource
import Mathlib.Tactic

/-! Proposition 5.1 for the flat dilations of Proposition 6.8. -/

public noncomputable section
open Filter MeasureTheory Metric Set Complex
open scoped ContDiff Topology ComplexConjugate ENNReal
namespace CriticalPoint

private abbrev projectionDisk (r : ℝ) : TopologicalSpace.Opens ℂ := ⟨ball 0 r, isOpen_ball⟩

private instance (r : ℝ) : IsFiniteMeasure (volume.restrict (projectionDisk r : Set ℂ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (measure_ball_lt_top
    (μ := (volume : Measure ℂ)) (x := 0) (r := r))⟩

/-- The weighted auxiliary row equations and transverse alignment imply the
coupled scalar projection equations on a smaller disk. The truncated Dirichlet
budget supplies square-integrable sources for the localized Wirtinger equations. -/
theorem weakLogEndSystem_of_dilation_projection_balance
    {w : ℂ → ℝ} {Q : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (ball 0 4) volume) (hG : IntegrableOn G (ball 0 4) volume)
    (hgradw : HasLogEndWeakGradient ⟨ball 0 4, isOpen_ball⟩ w G)
    (hQ : ∀ i j, IntegrableOn (fun z ↦ Q z i j) (ball 0 4) volume)
    (hproj : ∀ᵐ z ∂volume.restrict (ball 0 4), (Q z).IsSymm ∧ (Q z).trace = 1 ∧ Q z * Q z = Q z)
    (hal : ∀ᵐ z ∂volume.restrict (ball 0 4), ∀ i, ∑ j, Q z i j *
      inner ℝ (G z) (planarCoordinateAxis j) = inner ℝ (G z) (planarCoordinateAxis i))
    (hbal : HasPlanarWeightedProjectionBalance ⟨ball 0 4, isOpen_ball⟩ Q w G)
    (hstrip : ∀ m : ℕ, 0 < m → IntegrableOn (fun z ↦ ‖G z‖^2)
      (ball 0 4 ∩ {z | |w z| < (m:ℝ)}) volume) :
    WeakLogEndSystem ⟨ball 0 3, isOpen_ball⟩ w (fun z ↦ 2*Q z 0 0-1)
      (fun z ↦ 2*Q z 1 0) G 0 := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let D := projectionDisk 3
  let V := projectionDisk 4
  let a := fun z ↦ 2*Q z 0 0-1
  let b := fun z ↦ 2*Q z 1 0
  let μ := volume.restrict (D : Set ℂ)
  let ν := volume.restrict (V : Set ℂ)
  have hs : D ≤ V := ball_subset_ball (by norm_num : (3:ℝ) ≤ 4)
  have hm : μ ≤ ν := Measure.restrict_mono hs le_rfl
  have ha : AEStronglyMeasurable a ν :=
    (aestronglyMeasurable_const.mul (hQ 0 0).aestronglyMeasurable).sub aestronglyMeasurable_const
  have hb : AEStronglyMeasurable b ν := aestronglyMeasurable_const.mul (hQ 1 0).aestronglyMeasurable
  have hgeo : ∀ᵐ z ∂ν, a z ^ 2 + b z ^ 2 = 1 ∧
      ((a z : ℂ) + (b z : ℂ) * I) * conj (G z) = G z := by
    filter_upwards [hproj,hal] with z hq hf using planar_projection_scalar_geometry (Q z) (G z) hq hf
  have hab : ∀ᵐ z ∂ν, ‖a z‖ ≤ 1 ∧ ‖b z‖ ≤ 1 := by
    filter_upwards [hgeo] with z hz
    constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [hz.1,sq_nonneg (a z),sq_nonneg (b z)]
  have har := ae_restrict_of_ae_restrict_of_subset hs (hab.mono fun _ h ↦ h.1)
  have hbr := ae_restrict_of_ae_restrict_of_subset hs (hab.mono fun _ h ↦ h.2)
  have hgeor := ae_restrict_of_ae_restrict_of_subset hs hgeo
  have hGr := hG.mono_set hs
  have hwr := hw.mono_set hs
  have hFa : Integrable (fun z ↦ (2*b z) • (I*G z)) μ := by
    exact (hGr.const_mul I).smul_of_top_right ((memLp_top_of_bound (hb.mono_measure hm) 1 hbr).const_mul 2)
  have hFb : Integrable (fun z ↦ -(2*a z) • (I*G z)) μ := by
    exact (hGr.const_mul I).smul_of_top_right (((memLp_top_of_bound (ha.mono_measure hm) 1 har).const_mul 2).neg)
  have hweights (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (hf₁ : ∀ t, ‖f t‖ ≤ 1) :
      let t := fun z ↦ f (w z)
      let d := fun z ↦ deriv f (w z)
      HasLogEndWeakGradient D (fun z ↦ t z^2*a z) (fun z ↦
        (2*t z*d z*a z) • G z + (2*t z^2*b z) • (I*G z)) ∧
      HasLogEndWeakGradient D (fun z ↦ t z^2*b z) (fun z ↦
        (2*t z*d z*b z) • G z - (2*t z^2*a z) • (I*G z)) := by
    intro t d
    have ht : MemLp t ⊤ ν := memLp_top_of_bound
      (hf.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable) 1 (.of_forall fun _ ↦ hf₁ _)
    have hta : MemLp (fun z ↦ t z*a z) 2 ν := ((ht.mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ by simp)).mul
      (memLp_top_of_bound ha 1 (hab.mono fun _ h ↦ h.1)))
    have htb : MemLp (fun z ↦ t z*b z) 2 ν := ((ht.mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ by simp)).mul
      (memLp_top_of_bound hb 1 (hab.mono fun _ h ↦ h.2)))
    have hrow := planar_projection_wirtinger_tests (D := V) hw hG hgradw hQ
      (hproj.mono fun _ h ↦ ⟨h.1,h.2.1⟩) hal hbal hf hc
    obtain ⟨hdG,hS,hT⟩ := planar_cutoff_sources_memLp (D := V) hw.aestronglyMeasurable
      hG.aestronglyMeasurable hstrip hf hc
    obtain ⟨A,B,hA,hB,hda,hdb,hdiv⟩ := exists_local_weak_gradients_of_wirtinger
      hta htb hS hT (fun φ ↦ (hrow φ).1) (fun φ ↦ (hrow φ).2)
    exact cutoff_projection_weak_gradients (D := D)
      ((ht.mono_measure hm).integrable (by simp)) (hdG.mono_set hs)
      ((hasLogEndWeakGradient_compact_weight (D := V) hw hG hgradw hf hc).mono hs)
      (ha.mono_measure hm) (hb.mono_measure hm) (ae_of_all _ fun z ↦ hf₁ _)
      (hgeor.mono fun _ h ↦ h.1) (hgeor.mono fun _ h ↦ h.2)
      (hA.integrable (by norm_num)) (hB.integrable (by norm_num)) hda hdb hdiv
  refine ⟨hwr,hGr,ha.mono_measure hm,hb.mono_measure hm,hgeor.mono (fun _ h ↦ h.1),
    hgradw.mono hs,?_,?_,?_⟩
  · apply weak_projection_gradient_of_cutoffs (D := D) hwr.aestronglyMeasurable
      (ha.mono_measure hm) hGr hFa har
    intro f hf hc hf₁
    convert (hweights f hf hc hf₁).1 using 2
    module
  · apply weak_projection_gradient_of_cutoffs (D := D) hwr.aestronglyMeasurable
      (hb.mono_measure hm) hGr hFb hbr
    intro f hf hc hf₁
    convert (hweights f hf hc hf₁).2 using 2
    module
  · filter_upwards [hgeor] with z hz
    simpa [a,b] using hz.2

end CriticalPoint
