module

public import CriticalPoint.RevisedStatements
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Explicit inverse stereographic charts with complex overlap map `z ↦ z⁻¹`. -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff
namespace CriticalPoint

abbrev SphereAmbient := EuclideanSpace ℝ (Fin 3)

local instance : Fact (Module.finrank ℝ SphereAmbient = 2 + 1) := ⟨by simp [SphereAmbient]⟩

def stereoVector (s : ℝ) (z : ℂ) : SphereAmbient :=
  WithLp.toLp 2 ![2 * z.re / (1 + Complex.normSq z),
    2 * s * z.im / (1 + Complex.normSq z),
    s * (Complex.normSq z - 1) / (1 + Complex.normSq z)]

private lemma denom_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

lemma stereoVector_mem (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    stereoVector s z ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have h : ‖stereoVector s z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [stereoVector, Real.norm_eq_abs]
    field_simp [(denom_pos z).ne']
    simp only [sq_abs, hs, one_mul]
    nlinarith [Complex.normSq_apply z, congrArg (fun t : ℝ ↦ t * z.im ^ 2) hs,
      congrArg (fun t : ℝ ↦ t * (Complex.normSq z - 1) ^ 2) hs]
  nlinarith [norm_nonneg (stereoVector s z)]

def sphereStereo (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : TwoSphere :=
  ⟨stereoVector s z, stereoVector_mem s hs z⟩

/-- Inverse stereographic projection from the north pole, taking zero to the south pole. -/
def sphereNorthChart : ℂ → TwoSphere := sphereStereo 1 (by norm_num)

/-- Inverse stereographic projection from the south pole, taking zero to the north pole. -/
def sphereSouthChart : ℂ → TwoSphere := sphereStereo (-1) (by norm_num)

private lemma sphereStereo_smooth (s : ℝ) (hs : s ^ 2 = 1) :
    ContMDiff 𝓘(ℝ, ℂ) model ∞ (sphereStereo s hs) := by
  apply ContMDiff.codRestrict_sphere
  apply ContDiff.contMDiff
  apply (contDiff_piLp 2).2
  intro i
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z)
    simp_rw [Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  fin_cases i <;> simp [stereoVector] <;>
    apply ContDiff.div <;> first | fun_prop | exact fun z ↦ (denom_pos z).ne'

theorem sphereNorthChart_smooth : ContMDiff 𝓘(ℝ, ℂ) model ∞ sphereNorthChart :=
  sphereStereo_smooth _ _

theorem sphereSouthChart_smooth : ContMDiff 𝓘(ℝ, ℂ) model ∞ sphereSouthChart :=
  sphereStereo_smooth _ _

theorem sphereNorthChart_overlap {z : ℂ} (hz : z ≠ 0) :
    sphereNorthChart z = sphereSouthChart z⁻¹ := by
  have hn := (Complex.normSq_pos.mpr hz).ne'
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [sphereNorthChart, sphereSouthChart, sphereStereo, stereoVector,
    Complex.inv_re, Complex.inv_im] <;>
    field_simp [hn, (denom_pos z).ne'] <;> ring_nf <;>
    field_simp [(denom_pos z).ne'] <;> ring

def stereoInverse (s : ℝ) (p : SphereAmbient) : ℂ :=
  ⟨p 0 / (1 - s * p 2), s * p 1 / (1 - s * p 2)⟩

private lemma stereo_denom (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    1 - s * stereoVector s z 2 = 2 / (1 + Complex.normSq z) := by
  simp [stereoVector]
  field_simp [(denom_pos z).ne']
  nlinarith [congrArg (fun t : ℝ ↦ t * Complex.normSq z) hs]

private lemma stereoInverse_left (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    stereoInverse s (stereoVector s z) = z := by
  apply Complex.ext <;> simp only [stereoInverse, stereo_denom s hs] <;> simp [stereoVector] <;>
    field_simp [(denom_pos z).ne']
  nlinarith [congrArg (fun t : ℝ ↦ t * z.im) hs]

private lemma stereoInverse_smoothAt (s : ℝ) (p : SphereAmbient) (hp : 1 - s * p 2 ≠ 0) :
    ContDiffAt ℝ ∞ (stereoInverse s) p := by
  change ContDiffAt ℝ ∞ (fun x : SphereAmbient ↦ Complex.equivRealProdCLM.symm
    (x 0 / (1 - s * x 2), s * x 1 / (1 - s * x 2))) p
  apply Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
  apply ContDiffAt.prodMk <;> apply ContDiffAt.div <;> first | exact hp | fun_prop

/-- The complex coordinate obtained by projection from the north pole. -/
def sphereNorthCoordinate (p : TwoSphere) : ℂ := stereoInverse 1 p.val

@[simp] theorem sphereNorthCoordinate_chart (z : ℂ) :
    sphereNorthCoordinate (sphereNorthChart z) = z :=
  stereoInverse_left 1 (by norm_num) z

theorem sphereNorthCoordinate_smoothAt (z : ℂ) :
    ContMDiffAt model 𝓘(ℝ, ℂ) ∞ sphereNorthCoordinate (sphereNorthChart z) := by
  have hd : 1 - 1 * stereoVector 1 z 2 ≠ 0 := by
    rw [stereo_denom 1 (by norm_num)]
    exact div_ne_zero (by norm_num) (denom_pos z).ne'
  exact (stereoInverse_smoothAt 1 _ hd).contMDiffAt.comp (sphereNorthChart z)
    (contMDiff_coe_sphere (n := 2) (sphereNorthChart z))

/-- The complex coordinate obtained by projection from the south pole. -/
def sphereSouthCoordinate (p : TwoSphere) : ℂ :=
  ⟨p.val 0 / (1 - (-1) * p.val 2), (-1) * p.val 1 / (1 - (-1) * p.val 2)⟩

@[simp] theorem sphereSouthCoordinate_chart (z : ℂ) :
    sphereSouthCoordinate (sphereSouthChart z) = z :=
  stereoInverse_left (-1) (by norm_num) z

theorem sphereSouthCoordinate_smoothAt (z : ℂ) :
    ContMDiffAt model 𝓘(ℝ, ℂ) ∞ sphereSouthCoordinate (sphereSouthChart z) := by
  have hd : 1 - (-1) * stereoVector (-1) z 2 ≠ 0 := by
    rw [stereo_denom (-1) (by norm_num)]
    exact div_ne_zero (by norm_num) (denom_pos z).ne'
  exact (stereoInverse_smoothAt (-1) _ hd).contMDiffAt.comp (sphereSouthChart z)
    (contMDiff_coe_sphere (n := 2) (sphereSouthChart z))

private lemma sphereStereo_mfderiv_bijective (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) model (sphereStereo s hs) z) := by
  let inv : TwoSphere → ℂ := fun p ↦ stereoInverse s p
  have hi : MDifferentiableAt model 𝓘(ℝ, ℂ) inv (sphereStereo s hs z) := by
    have hden : 1 - s * stereoVector s z 2 ≠ 0 := by
      rw [stereo_denom s hs]
      exact div_ne_zero (by norm_num) (denom_pos z).ne'
    exact (((stereoInverse_smoothAt s _ hden).contMDiffAt).comp (sphereStereo s hs z)
      (contMDiff_coe_sphere (n := 2) (sphereStereo s hs z))).mdifferentiableAt (by simp)
  have heq : inv ∘ sphereStereo s hs = id := funext (stereoInverse_left s hs)
  have hcomp := mfderiv_comp z hi
    ((sphereStereo_smooth s hs z).mdifferentiableAt (by simp))
  have hleft : Function.Injective (mfderiv 𝓘(ℝ, ℂ) model (sphereStereo s hs) z) := by
    intro a b hab
    have h := congrArg (mfderiv model 𝓘(ℝ, ℂ) inv (sphereStereo s hs z)) hab
    change ((mfderiv model 𝓘(ℝ, ℂ) inv (sphereStereo s hs z)).comp
      (mfderiv 𝓘(ℝ, ℂ) model (sphereStereo s hs) z)) a =
      ((mfderiv model 𝓘(ℝ, ℂ) inv (sphereStereo s hs z)).comp
      (mfderiv 𝓘(ℝ, ℂ) model (sphereStereo s hs) z)) b at h
    rw [← hcomp, mfderiv_eq_fderiv, heq, fderiv_id] at h
    exact h
  refine ⟨hleft, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, ℂ) model (sphereStereo s hs) z).toLinearMap) ?_).mp hleft⟩
  change Module.finrank ℝ ℂ = Module.finrank ℝ Plane
  simp [Plane, Complex.finrank_real_complex]

theorem sphereNorthChart_mfderiv_bijective (z : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) model sphereNorthChart z) :=
  sphereStereo_mfderiv_bijective _ _ z

theorem sphereSouthChart_mfderiv_bijective (z : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) model sphereSouthChart z) :=
  sphereStereo_mfderiv_bijective _ _ z

private lemma stereo_hemisphere (s : ℝ) (hs : s ^ 2 = 1) (p : TwoSphere)
    (hp : s * p.val 2 ≤ 0) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ sphereStereo s hs z = p := by
  have hu := congrArg (fun r : ℝ ↦ r ^ 2) (norm_eq_of_mem_sphere p)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    one_pow] at hu
  have hd : 0 < 1 - s * p.val 2 := by linarith
  let z := stereoInverse s p.val
  have hq : Complex.normSq z = (1 + s * p.val 2) / (1 - s * p.val 2) := by
    simp only [z, stereoInverse, Complex.normSq_apply]
    field_simp [hd.ne']
    nlinarith [congrArg (fun t : ℝ ↦ t * p.val 1 ^ 2) hs,
      congrArg (fun t : ℝ ↦ t * p.val 2 ^ 2) hs]
  have hsum : 1 + Complex.normSq z = 2 / (1 - s * p.val 2) := by
    rw [hq]
    field_simp [hd.ne']
    ring
  refine ⟨z, ?_, ?_⟩
  · have hn : Complex.normSq z ≤ 1 := by
      rw [hq, div_le_one hd]
      linarith
    nlinarith [Complex.normSq_eq_norm_sq z]
  · apply Subtype.ext
    ext i
    change stereoVector s z i = p.val i
    fin_cases i
    · change 2 * z.re / (1 + Complex.normSq z) = _
      rw [hsum]
      simp [z, stereoInverse]
      field_simp [hd.ne']
    · change 2 * s * z.im / (1 + Complex.normSq z) = _
      rw [hsum]
      simp [z, stereoInverse]
      field_simp [hd.ne']
      nlinarith [congrArg (fun t : ℝ ↦ t * p.val 1) hs]
    · change s * (Complex.normSq z - 1) / (1 + Complex.normSq z) = p.val 2
      rw [hsum, hq]
      field_simp [hd.ne']
      nlinarith [congrArg (fun t : ℝ ↦ t * p.val 2) hs]

theorem sphereCharts_closedDisk_cover (p : TwoSphere) :
    (∃ z : ℂ, ‖z‖ ≤ 1 ∧ sphereNorthChart z = p) ∨
    (∃ z : ℂ, ‖z‖ ≤ 1 ∧ sphereSouthChart z = p) := by
  by_cases h : p.val 2 ≤ 0
  · exact Or.inl (stereo_hemisphere 1 (by norm_num) p (by simpa))
  · exact Or.inr (stereo_hemisphere (-1) (by norm_num) p (by simpa using (le_of_not_ge h)))

end CriticalPoint
