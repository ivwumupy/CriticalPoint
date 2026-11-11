module

public import CriticalPoint.Defs
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Arzelà–Ascoli on the expanding wavelength disks of Proposition 6.5. -/

public section
noncomputable section
open Filter Metric Set BoundedContinuousFunction
open scoped Topology NNReal BoundedContinuousFunction
namespace CriticalPoint

/-- A sequence of fields with eventual uniform value and Lipschitz bounds on each disk
has a locally uniformly convergent subsequence. The maps may be arbitrary outside
the expanding domains on which the estimates hold. -/
theorem exists_locallyUniform_subsequence_of_disk_bounds
    {F : Type*} [NormedAddCommGroup F] [ProperSpace F] (v : ℕ → Plane → F)
    (bounds : ∀ n : ℕ, ∃ B : ℝ, ∃ L : ℝ≥0, ∀ᶠ j in atTop,
      (∀ x ∈ closedBall (0 : Plane) n, ‖v j x‖ ≤ B) ∧
      LipschitzOnWith L (v j) (closedBall (0 : Plane) n)) :
    ∃ (φ : ℕ → ℕ) (V : Plane → F), StrictMono φ ∧ Continuous V ∧
      ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (v ∘ φ) V atTop K := by
  classical
  choose B L hgood using bounds
  let D (n : ℕ) := closedBall (0 : Plane) n
  let good (n j : ℕ) :=
    (∀ x ∈ D n, ‖v j x‖ ≤ B n) ∧ LipschitzOnWith (L n) (v j) (D n)
  let (n : ℕ) : CompactSpace (D n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (n j : ℕ) : D n →ᵇ F :=
    if h : good n j then mkOfCompact ⟨fun x ↦ v j x, h.2.continuousOn.domRestrict⟩ else 0
  have hLip (n j) : LipschitzWith (L n) (f n j) := by
    dsimp only [f]
    split
    next h => exact fun x y ↦ h.2 x.property y.property
    next => exact (LipschitzWith.const (0 : F)).weaken bot_le
  have hbound (n j) (x : D n) : ‖f n j x‖ ≤ max 0 (B n) := by
    dsimp only [f]
    split
    next h => exact (h.1 x x.property).trans (le_max_right _ _)
    next => simp
  let S (n : ℕ) := closure (range (f n))
  have hcompact (n : ℕ) : IsCompact (S n) := by
    apply arzela_ascoli (closedBall 0 (max 0 (B n))) (isCompact_closedBall _ _)
    · rintro _ x ⟨j, rfl⟩
      simpa using hbound n j x
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (L n)
      rintro ⟨_, j, rfl⟩
      exact hLip n j
  let (n : ℕ) : CompactSpace (S n) := isCompact_iff_compactSpace.mp (hcompact n)
  let q (j n : ℕ) : S n := ⟨f n j, subset_closure (mem_range_self _)⟩
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq q
  let V (x : Plane) := limUnder atTop (fun j ↦ v (φ j) x)
  have hlocal (n : ℕ) : TendstoUniformlyOn (v ∘ φ) V atTop (D n) := by
    have han : Tendsto (fun j ↦ f n (φ j)) atTop (𝓝 (a n).val) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_apply n).tendsto _ |>.comp ha)
    have happ (x : D n) : Tendsto (fun j ↦ f n (φ j) x) atTop (𝓝 ((a n).val x)) :=
      ((continuous_eval_const x).tendsto _).comp han
    have hgood' : ∀ᶠ j in atTop, good n (φ j) := hφ.tendsto_atTop.eventually (hgood n)
    have heq (x : D n) : V x = (a n).val x := by
      apply Filter.Tendsto.limUnder_eq
      exact (happ x).congr' (hgood'.mono fun j hj ↦ by simp only [f, dite_eq_left hj]; rfl)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hgood', Metric.tendsto_nhds.mp han ε hε] with j hj hdist x hx
    let y : D n := ⟨x, hx⟩
    change dist (V y) (v (φ j) y) < ε
    rw [heq y, ← show f n (φ j) y = v (φ j) y by simp only [f, dite_eq_left hj]; rfl, dist_comm]
    exact (dist_coe_le_dist y).trans_lt hdist
  have hlim (K : Set Plane) (hK : IsCompact K) : TendstoUniformlyOn (v ∘ φ) V atTop K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (hlocal n).mono (hR.trans (closedBall_subset_closedBall hn))
  refine ⟨φ, V, hφ, continuous_iff_continuousAt.mpr ?_, hlim⟩
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.ball (0 : Plane) n := by simpa using hn
  have hc : ContinuousOn V (D n) := (hlocal n).continuousOn
    ((hφ.tendsto_atTop.eventually (hgood n)).mono (fun j hj ↦ hj.2.continuousOn)).frequently
  exact (hc x (ball_subset_closedBall hx)).continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)

end CriticalPoint
