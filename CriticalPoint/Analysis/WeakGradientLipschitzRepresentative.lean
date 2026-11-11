module

public import CriticalPoint.Analysis.WeakGradientLipschitzConvolution
import CriticalPoint.Analysis.MollifierL1Convergence
import CriticalPoint.Analysis.BallAveragePointBound
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences

/-!
# A genuine Lipschitz representative from a bounded weak gradient

An integrable real function on an open planar set, with an actual integrable
weak gradient bounded a.e. by a finite nonnegative L, admits an L-Lipschitz
representative on a closed disk whose doubled closed disk lies in that set.
The representative agrees a.e. with the original function on the open disk.
No original continuity, pointwise convergence or representative is assumed.
Its extension off the closed disk is arbitrary; global Lipschitzness is not claimed.

Genuine normalized shrinking smooth bumps mollify the zero extension. The weak
gradient convolution theorem and convex mean-value estimate give the same L for
every smoothing, while actual L1 mollification converges to the zero extension.
Convolution by each nonnegative unit-mass kernel has a genuine global L1 bound.
A positive-volume ball average bounds the center values, hence all closed-disk values.
Arzela–Ascoli in the canonical compact-domain continuous-map space then supplies
a uniform subsequential limit retaining L. Actual L1 convergence gives a further
common a.e.-convergent subsequence; uniqueness of its pointwise limit identifies
the constructed function with the original function on the open disk.

Source: the first original-function regularity step in the bounded weak-derivative
bootstrap of Gu–Yau, Theorem5.4, p.19, following Weyl's lemma. This does not yet
prove the full smooth bootstrap, compactness of the original eigenfunction
sequence, or either final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Metric ContinuousLinearMap Filter
open scoped Convolution Topology

namespace CriticalPoint

private theorem weakGradientRep_integral_norm_convolution_le {w κ : ℂ → ℝ}
    (hw : Integrable w volume) (hκ : Integrable κ volume)
    (hκnonneg : ∀ y, 0 ≤ κ y) (hκmass : ∫ y, κ y ∂volume = 1) :
    (∫ x, ‖(w ⋆[lsmul ℝ ℝ, volume] κ) x‖ ∂volume) ≤ ∫ x, ‖w x‖ ∂volume := by
  have hmajor : Integrable ((fun y ↦ ‖w y‖) ⋆[lsmul ℝ ℝ, volume] κ) volume :=
    hw.norm.integrable_convolution (lsmul ℝ ℝ) hκ
  calc
    (∫ x, ‖(w ⋆[lsmul ℝ ℝ, volume] κ) x‖ ∂volume) ≤
        ∫ x, ((fun y ↦ ‖w y‖) ⋆[lsmul ℝ ℝ, volume] κ) x ∂volume := by
      apply integral_mono_ae (hw.integrable_convolution (lsmul ℝ ℝ) hκ).norm hmajor
      filter_upwards [] with x
      change ‖∫ y, w y * κ (x - y) ∂volume‖ ≤ ∫ y, ‖w y‖ * κ (x - y) ∂volume
      calc
        _ ≤ ∫ y, ‖w y * κ (x - y)‖ ∂volume := norm_integral_le_integral_norm _
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [norm_mul, Real.norm_of_nonneg (hκnonneg _)]
    _ = _ := by
      rw [integral_convolution (lsmul ℝ ℝ) hw.norm hκ]
      simp only [lsmul_apply, smul_eq_mul, hκmass, mul_one]

private theorem weakGradientRep_shrinking_bumps {R : ℝ} (hR : 0 < R) :
    ∃ σ : ℕ → ContDiffBump (0 : ℂ),
      (∀ n, (σ n).rOut ≤ R) ∧ Tendsto (fun n ↦ (σ n).rOut) atTop (𝓝 0) := by
  let ρ (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
  have hρ (n : ℕ) : 0 < ρ n := div_pos hR (by positivity)
  let σ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨ρ n / 2, ρ n, half_pos (hρ n), half_lt_self (hρ n)⟩
  refine ⟨σ, ?_, ?_⟩
  · intro n
    change ρ n ≤ R
    exact div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · change Tendsto ρ atTop (𝓝 0)
    simpa [ρ, div_eq_mul_inv] using
      (tendsto_const_nhds (x := R)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem weakGradientRep_ball_margin
    {Ω : TopologicalSpace.Opens ℂ} {c : ℂ} {R : ℝ}
    (hclosed : closedBall c (2 * R) ⊆ (Ω : Set ℂ))
    {σ : ContDiffBump (0 : ℂ)} (hσR : σ.rOut ≤ R) :
    ∀ x ∈ closedBall c R, closedBall x σ.rOut ⊆ (Ω : Set ℂ) := by
  intro x hx y hy
  apply hclosed
  apply mem_closedBall.mpr
  calc
    dist y c ≤ dist y x + dist x c := dist_triangle y x c
    _ ≤ σ.rOut + R := add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hx)
    _ ≤ R + R := add_le_add hσR (le_refl R)
    _ = 2 * R := (two_mul R).symm

private theorem weakGradientRep_ascoli
    {v : ℕ → ℂ → ℝ} {c : ℂ} {R B : ℝ} {L : NNReal}
    (hLip : ∀ n, LipschitzOnWith L (v n) (closedBall c R))
    (hbound : ∀ n x, x ∈ closedBall c R → ‖v n x‖ ≤ B) :
    ∃ u : ℂ → ℝ, LipschitzOnWith L u (closedBall c R) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ x ∈ closedBall c R, Tendsto (fun n ↦ v (φ n) x) atTop (𝓝 (u x)) := by
  classical
  let S : Set ℂ := closedBall c R
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall c R)
  let F (n : ℕ) : C(S, ℝ) :=
    ⟨fun x ↦ v n x, (lipschitzOnWith_iff_restrict.mp (hLip n)).continuous⟩
  have hFLip (n : ℕ) : LipschitzWith L (F n) :=
    lipschitzOnWith_iff_restrict.mp (hLip n)
  have hFbound (n : ℕ) (x : S) : ‖F n x‖ ≤ B :=
    hbound n x x.property
  let e := ContinuousMap.isometryEquivBoundedOfCompact S ℝ
  have hEq : Equicontinuous
      (fun f : Set.range (e ∘ F) ↦ ((f.val : BoundedContinuousFunction S ℝ) : S → ℝ)) :=
    (LipschitzWith.uniformEquicontinuous _ L (by
      rintro ⟨f, n, rfl⟩
      exact hFLip n)).equicontinuous
  have hcompact' := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℝ) B) (isCompact_closedBall _ _) (Set.range (e ∘ F))
    (by
      rintro f x ⟨n, rfl⟩
      simpa [e, Function.comp_def, mem_closedBall, dist_zero_right] using
        hFbound n x) hEq
  have hcompact : IsCompact (closure (Set.range F)) := by
    apply e.toHomeomorph.isCompact_image.mp
    rw [e.toHomeomorph.image_closure]
    simpa [e, Set.range_comp] using hcompact'
  obtain ⟨g, _, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  have hpoint (x : S) : Tendsto (fun n ↦ F (φ n) x) atTop (𝓝 (g x)) :=
    ((continuous_eval_const x).tendsto g).comp hlim
  have hgLip : LipschitzWith L (g : S → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hpoint x).dist (hpoint y))
      (Eventually.of_forall fun n ↦ (hFLip (φ n)).dist_le_mul x y)
  let u : ℂ → ℝ := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0
  have hu (x : S) : u x = g x := by
    exact dite_eq_left x.property
  refine ⟨u, ?_, φ, hφ, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hu ⟨x, hx⟩, hu ⟨y, hy⟩]
    exact hgLip.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  · intro x hx
    change Tendsto (fun n ↦ F (φ n) (⟨x, hx⟩ : S)) atTop (𝓝 (u x))
    rw [hu ⟨x, hx⟩]
    exact hpoint _

private theorem weakGradientRep_ae_eq_of_subseq_limit
    {v : ℕ → ℂ → ℝ} {w u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hL1 : Tendsto (fun n ↦ eLpNorm (v n - w) 1 volume) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hpoint : ∀ x ∈ closedBall c R,
      Tendsto (fun n ↦ v (φ n) x) atTop (𝓝 (u x))) :
    u =ᵐ[volume.restrict (ball c R)] w := by
  have hmeasure : TendstoInMeasure volume (fun n ↦ v (φ n)) atTop w :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simp) (hL1.comp hφ.tendsto_atTop)
  obtain ⟨θ, hθ, hAE⟩ := hmeasure.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem measurableSet_ball] with x hx hxball
  exact tendsto_nhds_unique
    ((hpoint x (ball_subset_closedBall hxball)).comp hθ.tendsto_atTop) hx

/-- An actual bounded weak gradient gives a same-L Lipschitz representative of the original
function on an interior closed disk, with genuine restricted-volume a.e. agreement. -/
theorem exists_lipschitzOnWith_ae_eq_of_bounded_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ y in (Ω : Set ℂ), w y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y in (Ω : Set ℂ), inner ℝ (G y) v * ψ y))
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ᵐ y ∂volume.restrict (Ω : Set ℂ), ‖G y‖ ≤ L)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hclosed : closedBall c (2 * R) ⊆ (Ω : Set ℂ)) :
    ∃ f : ℂ → ℝ, LipschitzOnWith (NNReal.mk L hL) f (closedBall c R) ∧
      f =ᵐ[volume.restrict (ball c R)] w := by
  let w₀ : ℂ → ℝ := (Ω : Set ℂ).indicator w
  have hw₀ : Integrable w₀ volume := hw.integrable_indicator Ω.isOpen.measurableSet
  obtain ⟨σ, hσR, hσlim⟩ := weakGradientRep_shrinking_bumps hR
  let v (n : ℕ) : ℂ → ℝ := w₀ ⋆[lsmul ℝ ℝ, volume] (σ n).normed volume
  obtain ⟨hVInt, hVL1⟩ :
      (∀ n, Integrable (v n) volume) ∧
        Tendsto (fun n ↦ eLpNorm (v n - w₀) 1 volume) atTop (𝓝 0) := by
    exact integrable_convolution_and_tendsto_eLpNorm_one hw₀
      (fun n ↦ (σ n).contDiff_normed) (fun n ↦ (σ n).hasCompactSupport_normed)
      (fun n ↦ (σ n).nonneg_normed) (fun n ↦ (σ n).integral_normed)
      (fun n ↦ (σ n).tsupport_normed_eq.le) (fun n ↦ (σ n).rOut_pos) hσlim
  have hLip (n : ℕ) : LipschitzOnWith (NNReal.mk L hL) (v n) (closedBall c R) :=
    lipschitzOnWith_convolution_of_bounded_weak_gradient hw hG hgrad hL hbound
      (σ n).contDiff_normed (σ n).hasCompactSupport_normed (σ n).nonneg_normed
      (σ n).integral_normed (σ n).tsupport_normed_eq.le (convex_closedBall c R)
      (weakGradientRep_ball_margin hclosed (hσR n))
  let A : ℝ := ∫ x, ‖w₀ x‖ ∂volume
  let d : ℝ := volume.real (ball c R)
  have hlocal (n : ℕ) : (∫ x in ball c R, ‖v n x‖ ∂volume) ≤ A := by
    apply (setIntegral_le_integral (hVInt n).norm
      (Eventually.of_forall fun x ↦ norm_nonneg (v n x))).trans
    exact weakGradientRep_integral_norm_convolution_le hw₀
      (σ n).integrable_normed (σ n).nonneg_normed (σ n).integral_normed
  have hC (n : ℕ) : ‖v n c‖ ≤ A / d + L * R := by
    apply (norm_center_le_average_norm_add_of_lipschitzOnWith
      hR (hVInt n).integrableOn (hLip n)).trans
    exact add_le_add (div_le_div_of_nonneg_right (hlocal n)
      (show 0 ≤ d from ENNReal.toReal_nonneg)) (le_refl (L * R))
  have hvalues (n : ℕ) (x : ℂ) (hx : x ∈ closedBall c R) :
      ‖v n x‖ ≤ A / d + 2 * L * R := by
    calc
      ‖v n x‖ = dist (v n x) 0 := (dist_zero_right _).symm
      _ ≤ dist (v n x) (v n c) + dist (v n c) 0 := dist_triangle _ _ _
      _ ≤ L * R + (A / d + L * R) :=
        add_le_add
          (((hLip n).dist_le_mul x hx c (mem_closedBall_self hR.le)).trans
            (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) hL))
          (by simpa only [dist_zero_right] using hC n)
      _ = A / d + 2 * L * R := by ring
  obtain ⟨u, huLip, φ, hφ, hpoint⟩ := weakGradientRep_ascoli hLip hvalues
  have huAE : u =ᵐ[volume.restrict (ball c R)] w₀ :=
    weakGradientRep_ae_eq_of_subseq_limit hVL1 hφ hpoint
  refine ⟨u, huLip, huAE.trans ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hxΩ : x ∈ (Ω : Set ℂ) := hclosed (mem_closedBall.mpr (by
    have hxR := mem_ball.mp hx
    linarith))
  exact indicator_of_mem hxΩ w

end CriticalPoint
