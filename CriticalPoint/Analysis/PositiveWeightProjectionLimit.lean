module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic

/-!
# Full-sequence strong recovery from a positive weighted tensor limit

On an actual finite measure space, consider actual fields P_j,Q_j with uniformly
bounded Q_j, scalar fields v_j converging strongly in L3 to v, and a genuinely
strong L3/2 limit A of f(v_j)*(P_j-T), where f(s)=1/(1+s^2). Assume that the
actual weighted differences f(v_j)*(P_j-Q_j) vanish in L3/2. Then the full
sequence Q_j converges strongly in L3 to the explicit field
Q=(1+v^2)*A+T. The limit is genuinely a.e. strongly measurable, belongs to L3,
has the same a.e. bound, and retains every supplied pointwise closed constraint
S(x) satisfied a.e. by Q_j. The exact identity f(v)*(Q-T)=A holds pointwise.
No Q convergence, tensor compactness, or original-sequence error estimate is
assumed covertly: the two weighted convergence inputs are explicit.

Every subsequence has a common a.e. convergent subsubsequence for the three
actual Lp limits. The positive profile has the exact inverse 1+v_j^2, so the
actual affine identity recovers Q_j pointwise and passes to the explicit limit;
no global positive lower bound on f(v) is needed. Closed constraints and the
uniform norm bound pass along one such subsequence. The bound gives genuine
uniform integrability, and finite-measure Vitali convergence upgrades every
recovered subsubsequence to strong L3. The subsequence criterion then proves
strong convergence along the full sequence. A real normed vector space and the
explicit a.e. strong measurability hypotheses suffice; completeness and a
separability or Borel structure on the codomain are not required.

For actual surface-chart tensor consumers E is Plane ->L[Real] Plane and the
measure is restricted to a compact subset of the true chart target. Closed
constraints must encode the original metric's rank-one orthogonal projections
in the actual chart, not Euclidean self-adjointness of a nonisometric chart.
This module does not equate coordinate operator norms with intrinsic
Hilbert-Schmidt norms or supply the separate tensor compactness argument.

Source role: Gu-Yau, `critical-points.pdf`, the weighted projection-limit
recovery in the compactness argument. The original P_j-Q_j error must be
derived from the actual projection-difference/Lorentzian estimates before
applying this standalone transfer to the original sequence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace CriticalPoint.PositiveWeightProjectionLimit

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem exists_ae_recovery_subsequence
    (vSeq : ℕ → α → ℝ) (v : α → ℝ) (PSeq QSeq : ℕ → α → E) (A : α → E) (T : E)
    (hv : Tendsto (fun n ↦ eLpNorm (vSeq n-v) 3 μ) atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ eLpNorm ((fun x ↦ auxiliaryTensorWeight (vSeq n x) • (PSeq n x-T))-A)
      (3/2) μ) atTop (𝓝 0))
    (herror : Tendsto (fun n ↦ eLpNorm (fun x ↦ auxiliaryTensorWeight (vSeq n x) •
      (PSeq n x-QSeq n x)) (3/2) μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ QSeq (φ n) x) atTop (𝓝 ((1+v x^2) • A x+T)) := by
  have hp : (3/2 : ℝ≥0∞)≠0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩
  obtain ⟨φ,hφ,hvφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (3 : ℝ≥0∞)≠0) hv).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hAψ⟩ := ((tendstoInMeasure_of_tendsto_eLpNorm hp hA).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have herr : Tendsto (fun n ↦ eLpNorm ((fun x ↦ auxiliaryTensorWeight (vSeq n x) •
      (PSeq n x-QSeq n x))-(0 : α → E)) (3/2) μ) atTop (𝓝 0) := by simpa only [sub_zero] using herror
  obtain ⟨θ,hθ,herrθ⟩ := ((tendstoInMeasure_of_tendsto_eLpNorm hp herr).comp
    (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ ∘ θ,hφ.comp (hψ.comp hθ),?_⟩
  filter_upwards [hvφ,hAψ,herrθ] with x hxv hxA hxe
  have hv' := hxv.comp (hψ.tendsto_atTop.comp hθ.tendsto_atTop)
  have hA' := hxA.comp hθ.tendsto_atTop
  have hdiff := hA'.sub hxe
  have hcoef : Tendsto (fun n ↦ 1+vSeq (φ (ψ (θ n))) x^2) atTop (𝓝 (1+v x^2)) :=
    tendsto_const_nhds.add (hv'.pow 2)
  have hrec := (hcoef.smul hdiff).add_const T
  convert hrec using 1
  · funext n
    dsimp only [Function.comp_apply]
    have hc : 1+vSeq (φ (ψ (θ n))) x^2≠0 := ne_of_gt (by positivity)
    simp only [auxiliaryTensorWeight]
    rw [← smul_sub,smul_smul,mul_inv_cancel₀ hc,one_smul]
    abel
  · simp only [Pi.zero_apply,sub_zero]

omit [NormedSpace ℝ E] [IsFiniteMeasure μ] in
private theorem bounded_unifIntegrable_three
    (QSeq : ℕ → α → E) (hQ : ∀ n, AEStronglyMeasurable (QSeq n) μ)
    {B : ℝ} (hB : 0≤B) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖QSeq n x‖≤B) :
    UnifIntegrable QSeq 3 μ := by
  apply unifIntegrable_of (by norm_num) (by norm_num) hQ
  intro ε hε
  let C : ℝ≥0 := ⟨B+1,by positivity⟩
  refine ⟨C,?_⟩
  intro n
  have hz : {x | C≤‖QSeq n x‖₊}.indicator (QSeq n)=ᵐ[μ] 0 := by
    filter_upwards [hbound n] with x hx
    rw [Set.indicator_of_notMem]
    · rfl
    · change ¬ B+1≤‖QSeq n x‖
      linarith
  rw [eLpNorm_congr_ae hz]
  simp

end CriticalPoint.PositiveWeightProjectionLimit

open CriticalPoint.PositiveWeightProjectionLimit
namespace CriticalPoint

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} [IsFiniteMeasure μ]

public theorem strong_L3_limit_of_weighted_approximation
    (vSeq : ℕ → α → ℝ) (v : α → ℝ) (PSeq QSeq : ℕ → α → E) (A : α → E) (T : E)
    (hvm : AEStronglyMeasurable v μ) (hAm : AEStronglyMeasurable A μ)
    (hQm : ∀ n, AEStronglyMeasurable (QSeq n) μ)
    (hv : Tendsto (fun n ↦ eLpNorm (vSeq n-v) 3 μ) atTop (𝓝 0))
    (hA : Tendsto (fun n ↦ eLpNorm ((fun x ↦ auxiliaryTensorWeight (vSeq n x) • (PSeq n x-T))-A)
      (3/2) μ) atTop (𝓝 0))
    (herror : Tendsto (fun n ↦ eLpNorm (fun x ↦ auxiliaryTensorWeight (vSeq n x) •
      (PSeq n x-QSeq n x)) (3/2) μ) atTop (𝓝 0))
    {B : ℝ} (hB : 0≤B) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖QSeq n x‖≤B)
    (S : α → Set E) (hS : ∀ x, IsClosed (S x)) (hQin : ∀ n, ∀ᵐ x ∂μ, QSeq n x∈S x) :
    let Q : α → E := fun x ↦ (1+v x^2) • A x+T
    AEStronglyMeasurable Q μ ∧ MemLp Q 3 μ ∧ (∀ᵐ x ∂μ, ‖Q x‖≤B) ∧
      (∀ᵐ x ∂μ, Q x∈S x) ∧
      (∀ x, auxiliaryTensorWeight (v x) • (Q x-T)=A x) ∧
      Tendsto (fun n ↦ eLpNorm (QSeq n-Q) 3 μ) atTop (𝓝 0) := by
  let Q : α → E := fun x ↦ (1+v x^2) • A x+T
  have hQ : AEStronglyMeasurable Q μ :=
    ((aestronglyMeasurable_const.add (hvm.pow 2)).smul hAm).add_const T
  have hball : ∀ᵐ x ∂μ, ∀ n, ‖QSeq n x‖≤B := ae_all_iff.mpr hbound
  have hmem : ∀ᵐ x ∂μ, ∀ n, QSeq n x∈S x := ae_all_iff.mpr hQin
  obtain ⟨φ,hφ,hconv⟩ := exists_ae_recovery_subsequence vSeq v PSeq QSeq A T hv hA herror
  have hQbound : ∀ᵐ x ∂μ, ‖Q x‖≤B := by
    filter_upwards [hconv,hball] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun n ↦ hbx (φ n))
  have hQmem : ∀ᵐ x ∂μ, Q x∈S x := by
    filter_upwards [hconv,hmem] with x hx hmx
    exact (hS x).mem_of_tendsto hx (Eventually.of_forall fun n ↦ hmx (φ n))
  have hQlp : MemLp Q 3 μ := MemLp.of_bound hQ B hQbound
  refine ⟨hQ,hQlp,hQbound,hQmem,?_,?_⟩
  · intro x
    dsimp only [Q]
    rw [add_sub_cancel_right,auxiliaryTensorWeight,smul_smul,inv_mul_cancel₀ (ne_of_gt (by positivity)),one_smul]
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ψ,hψ,hlim⟩ := exists_ae_recovery_subsequence (vSeq ∘ ns) v
      (PSeq ∘ ns) (QSeq ∘ ns) A T (hv.comp hns) (hA.comp hns) (herror.comp hns)
    refine ⟨ψ,?_⟩
    exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n ↦ hQm (ns (ψ n))) hQlp
      (bounded_unifIntegrable_three _ (fun n ↦ hQm (ns (ψ n))) hB (fun n ↦ hbound (ns (ψ n)))) hlim

end CriticalPoint
