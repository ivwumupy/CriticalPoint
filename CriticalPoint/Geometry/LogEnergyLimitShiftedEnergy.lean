module

public import CriticalPoint.Geometry.LogEnergyLimitTruncatedEnergy
public import CriticalPoint.Analysis.TruncatedEnergySmoothShift
public import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp


/-!
# Shifted coordinate energy of the original logarithmic-energy sequence

For the actual compact connected smooth surface and fixed Riemannian metric,
consider positive-eigenvalue Morse eigenfunctions with regular zero sets,
bounded critical count, and mean-zero logarithmic energy. A measurable strong
L3 limit and any genuine L3/2 weak gradient of its compact chart localization
have the actual strict-sublevel energy bound proved for this original sequence.
After a native real linear isometry from the model plane to the complex plane,
an arbitrary smooth additive scalar preserves the weak equation and the local
linear strict-sublevel energy bound. No truncated-energy estimate is assumed.

The cutoff is supported in the actual chart source and equals one on the
inverse of the chosen open coordinate domain, which lies in the true chart
target. Consequently the output scalar is literally the original limit composed
with the inverse chart, plus the smooth scalar. Every native compact smooth test
has an integrable scalar-derivative pairing and gradient pairing satisfying the
actual integration-by-parts identity. On each ball whose closure stays in the
coordinate domain the scalar and gradient are L3/2 and L1, and the squared
gradient is integrable on each strict scalar sublevel with a linear integer-level
bound. This is the energy input to Gu–Yau Theorem 5.4 (pp18–19), derived from the
original-sequence estimate of Proposition 4.2 (p13).

Strong L3 convergence gives L3 membership of the limit by comparison with one
smooth sequence term. The actual metric chart localization estimate then gives
L3 membership of the localized scalar. The original-sequence truncated-energy
theorem supplies its actual energy bound, and the proved isometry/smooth-shift
transfer supplies the shifted weak pair and energy. A pointwise cutoff identity
on the true target identifies both restricted test identities and exact strict
level sets with those of the original coordinate limit. No isothermal-chart
existence or regularity of the limit is introduced.
-/

public section

open MeasureTheory Set Filter Metric Bundle
open scoped Topology ContDiff ENNReal Manifold
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

private theorem shifted_limit_memLp
    (g : SmoothMetric M) (u : ℕ → M → ℝ)
    (hu : ∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u n))
    (v : M → ℝ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - v) 3 (riemannianVolume g)) atTop (𝓝 0)) :
    MemLp v 3 (riemannianVolume g) := by
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from by simp))).exists
  have hdiff : MemLp (u n - v) 3 (riemannianVolume g) := hn
  have hUn : MemLp (u n) 3 (riemannianVolume g) :=
    (hu n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  convert hUn.sub hdiff using 1
  ext x
  simp

private theorem shifted_localization_memLp
    (g : SmoothMetric M) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source)
    (v : M → ℝ) (hv : Measurable v) (hvLp : MemLp v 3 (riemannianVolume g)) :
    MemLp (chartScalarLocalization p (fun x ↦ χ x * v x)) 3 volume := by
  obtain ⟨C, _, hLp, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    (3 : ℝ≥0∞) (by norm_num) (by norm_num)
  obtain ⟨_, hbound⟩ := hLp v hv
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvLp.eLpNorm_lt_top)


variable [ConnectedSpace M]

theorem local_shifted_gradient_energy_of_normalized_logEnergy_sequence (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0<lam n) →
      (∀ n, IsMorse (u n)) → (∀ n, ZeroIsRegular (u n)) →
      (∀ n, (criticalSet (u n)).encard≤N) →
      (∀ n, (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x)) ∂riemannianVolume g)=0) →
    ∀ (v : M → ℝ), Measurable v →
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x)))-v)
        3 (riemannianVolume g)) atTop (𝓝 0) →
    ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ,ℝ) ∞ χ →
      tsupport χ⊆(extChartAt model p).source →
    ∀ (G : Plane → Plane), MemLp G (3/2) volume →
      (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, chartScalarLocalization p (fun x ↦ χ x*v x) z*fderiv ℝ (ψ : Plane → ℝ) z a)=
          -(∫ z, inner ℝ (G z) a*ψ z)) →
    ∀ (J : Plane ≃ₗᵢ[ℝ] ℂ) (Ω : TopologicalSpace.Opens ℂ),
      (∀ z ∈ Ω, J.symm z ∈ (extChartAt model p).target) →
      (∀ z ∈ Ω, χ ((extChartAt model p).symm (J.symm z)) = 1) →
    ∀ (σ : ℂ → ℝ), ContDiffOn ℝ ∞ σ (Ω : Set ℂ) →
    let w : ℂ → ℝ := fun z ↦ v ((extChartAt model p).symm (J.symm z)) + σ z
    let Gw : ℂ → ℂ := fun z ↦ J (G (J.symm z)) +
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)
    (∀ (a : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      IntegrableOn (fun z ↦ w z * fderiv ℝ (ψ : ℂ → ℝ) z a) Ω volume ∧
      IntegrableOn (fun z ↦ inner ℝ (Gw z) a * ψ z) Ω volume ∧
      (∫ z in Ω, w z * fderiv ℝ (ψ : ℂ → ℝ) z a) =
        -(∫ z in Ω, inner ℝ (Gw z) a * ψ z)) ∧
    ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c r ⊆ (Ω : Set ℂ) →
      MemLp w (3/2) (volume.restrict (ball c r)) ∧
      MemLp Gw (3/2) (volume.restrict (ball c r)) ∧
      IntegrableOn w (ball c r) volume ∧ IntegrableOn Gw (ball c r) volume ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        IntegrableOn (fun z ↦ ‖Gw z‖ ^ 2) (ball c r ∩ {z | |w z| < (m : ℝ)}) volume ∧
        (∫ z in ball c r ∩ {z | |w z| < (m : ℝ)}, ‖Gw z‖ ^ 2) ≤ C * (m : ℝ) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hm hreg hN hmean v hv hlim p χ hχ hs G hG hgrad J Ω hΩ hχone σ hσ
  let V : ℕ → M → ℝ := fun n x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))
  have hV (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (V n) :=
    log_energy_contMDiff (u n) (hu n).1 (hlam n) (hreg n)
  have hvLp : MemLp v 3 (riemannianVolume g) := shifted_limit_memLp g V hV v hlim
  have hfLp := shifted_localization_memLp g p χ hχ hs v hv hvLp
  have hE := local_truncated_gradient_energy_of_normalized_logEnergy_sequence g N
    u lam hu hlam hm hreg hN hmean v hv hlim p χ hχ hs G hG hgrad
  have hdata := coordinate_smooth_shift_weak_gradient_truncated_energy J hfLp hG hgrad hE Ω σ hσ
  let f : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x * v x)
  let w₀ : ℂ → ℝ := fun z ↦ f (J.symm z) + σ z
  let w : ℂ → ℝ := fun z ↦ v ((extChartAt model p).symm (J.symm z)) + σ z
  let Gw : ℂ → ℂ := fun z ↦ J (G (J.symm z)) +
    (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ σ z)
  have heq : EqOn w₀ w (Ω : Set ℂ) := by
    intro z hz
    have hf : f (J.symm z) = χ ((extChartAt model p).symm (J.symm z)) *
        v ((extChartAt model p).symm (J.symm z)) := by
      dsimp only [f, chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨J.symm z, hΩ z hz⟩
    simp only [w₀, w, hf, hχone z hz, one_mul]
  obtain ⟨hweak, hlocal⟩ := hdata
  constructor
  · intro a ψ
    obtain ⟨hL, hR, hEq⟩ := hweak a ψ
    have heqL : (fun z ↦ w₀ z * fderiv ℝ (ψ : ℂ → ℝ) z a) =ᵐ[volume.restrict Ω]
        (fun z ↦ w z * fderiv ℝ (ψ : ℂ → ℝ) z a) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      rw [heq hz]
    refine ⟨hL.congr heqL, hR, ?_⟩
    exact (integral_congr_ae heqL).symm.trans hEq
  · intro c r hr hclosed
    obtain ⟨hw, hGw, hwI, hGwI, C, hC, henergy⟩ := hlocal c r hr hclosed
    have heqball : w₀ =ᵐ[volume.restrict (ball c r)] w := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      exact heq (hclosed (ball_subset_closedBall hz))
    refine ⟨hw.ae_eq heqball, hGw, hwI.congr heqball, hGwI, C, hC, ?_⟩
    intro m hmpos
    have hsets : ball c r ∩ {z | |w₀ z| < (m : ℝ)} =
        ball c r ∩ {z | |w z| < (m : ℝ)} := by
      ext z
      constructor
      · rintro ⟨hz, hmz⟩
        refine ⟨hz, ?_⟩
        change |w z| < (m : ℝ)
        rw [← heq (hclosed (ball_subset_closedBall hz))]
        exact hmz
      · rintro ⟨hz, hmz⟩
        refine ⟨hz, ?_⟩
        change |w₀ z| < (m : ℝ)
        rw [heq (hclosed (ball_subset_closedBall hz))]
        exact hmz
    have h := henergy m hmpos
    change IntegrableOn (fun z ↦ ‖Gw z‖ ^ 2) (ball c r ∩ {z | |w₀ z| < (m : ℝ)}) volume ∧
      (∫ z in ball c r ∩ {z | |w₀ z| < (m : ℝ)}, ‖Gw z‖ ^ 2) ≤ C * (m : ℝ) at h
    rwa [hsets] at h

end CriticalPoint
