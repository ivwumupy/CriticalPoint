module

public import CriticalPoint.Geometry.ChartEllipticCoefficient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases

/-!
# Uniform finite elliptic coefficient jets near a smooth metric

For any actual smooth surface metric, native chart, compact subset of its true
chart target, and finite derivative order, one metric neighborhood has common
positive density and ellipticity lower bounds and a common upper bound for all
coefficient and density jets through that order. The constants precede the
nearby metric. The topology is exactly `smoothMetricTopology`, and all derivative
norms are the native multilinear operator norms. The compact set may be empty;
no compactness or separation assumption on the manifold is required.

The defining metric jets give joint continuity when both the metric and the
spatial evaluation point move. The Taylor composition formula and products
preserve this property. Applying them to the actual component matrix,
determinant, positive square root, cofactor inverse, and native matrix-to-operator
map gives joint continuity of every jet of `metricDensity` and
`chartEllipticCoefficient`. Positive definiteness on the chart target justifies
the square root and reciprocal derivatives. Compactness then gives bounds in a
single metric neighborhood: positivity is applied to the density and the
coefficient quadratic form on unit vectors, while finite intersections give
all jet bounds. Homogeneity extends ellipticity to every vector.

Source: the C-infinity topology in Gu–Yau, `critical-points.pdf`, p. 2,
Theorem 1.2, and the actual local Laplace coefficient in Uhlenbeck (1976),
pp. 1074–1076, Theorem 8. This supplies the uniform geometric coefficient data
for quantitative local elliptic estimates in the general-metric C2 stability
argument for eigenfunctions.
-/

public section

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology UniformConvergence Matrix.Norms.Elementwise

noncomputable section
namespace CriticalPoint

section Jets
variable {A E F G : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private structure JointJets (f : A → E → F) (K : Set E) : Prop where
  smooth : ∀ a, ∀ x ∈ K, ContDiffAt ℝ ∞ (f a) x
  jet : ∀ n : ℕ, Continuous (fun a : A × K ↦ iteratedFDeriv ℝ n (f a.1) a.2)

private theorem JointJets.value {f : A → E → F} {K : Set E}
    (hf : JointJets f K) : Continuous (fun a : A × K ↦ f a.1 a.2) := by
  simpa only [iteratedFDeriv_zero_apply] using (hf.jet 0).eval_const (0 : Fin 0 → E)

private theorem JointJets.comp {f : A → E → F} {K : Set E}
    (hf : JointJets f K) (φ : F → G)
    (hφ : ∀ a, ∀ x ∈ K, ContDiffAt ℝ ∞ φ (f a x)) :
    JointJets (fun a ↦ φ ∘ f a) K := by
  refine ⟨fun a x hx ↦ (hφ a x hx).comp x (hf.smooth a x hx), fun n ↦ ?_⟩
  have houter (k : ℕ) : Continuous (fun a : A × K ↦ iteratedFDeriv ℝ k φ (f a.1 a.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact ((hφ a.1 a.2 a.2.property).continuousAt_iteratedFDeriv (by simp)).comp (x := a)
      hf.value.continuousAt
  have hcomp (a : A × K) : iteratedFDeriv ℝ n (φ ∘ f a.1) a.2 =
      (ftaylorSeries ℝ φ (f a.1 a.2)).taylorComp (ftaylorSeries ℝ (f a.1) a.2) n :=
    iteratedFDeriv_comp (hφ a.1 a.2 a.2.property) (hf.smooth a.1 a.2 a.2.property) (by simp)
  simp_rw [hcomp, FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
  apply continuous_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  change Continuous (fun a : A × K ↦ B (iteratedFDeriv ℝ c.length φ (f a.1 a.2))
    (fun i ↦ iteratedFDeriv ℝ (c.partSize i) (f a.1) a.2))
  exact (B.continuous.comp (houter c.length)).eval (continuous_pi (fun i ↦ hf.jet _))

private theorem JointJets.prodMk {f : A → E → F} {g : A → E → G} {K : Set E}
    (hf : JointJets f K) (hg : JointJets g K) :
    JointJets (fun a y ↦ (f a y, g a y)) K := by
  refine ⟨fun a x hx ↦ (hf.smooth a x hx).prodMk (hg.smooth a x hx), fun n ↦ ?_⟩
  have heq (a : A × K) : iteratedFDeriv ℝ n (fun y ↦ (f a.1 y, g a.1 y)) a.2 =
      (iteratedFDeriv ℝ n (f a.1) a.2).prod (iteratedFDeriv ℝ n (g a.1) a.2) :=
    iteratedFDeriv_prodMk (hf.smooth a.1 a.2 a.2.property)
      (hg.smooth a.1 a.2 a.2.property) (by simp)
  simp_rw [heq]
  exact (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n ↦ E) F G).continuous.comp
    ((hf.jet n).prodMk (hg.jet n))

end Jets

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

private theorem metricComponent_jointJets (p : M) (i j : Fin 2) (K : Set Plane)
    (hU : K ⊆ (extChartAt model p).target) :
    JointJets (fun g : SmoothMetric M ↦ metricComponent g p i j) K := by
  refine ⟨fun g z hz ↦ (metricComponent_contDiffOn g p i j).contDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (hU hz)), fun n ↦ ?_⟩
  have hJ : Continuous (metricJets (M := M)) := continuous_induced_dom
  have hC : Continuous (fun h : SmoothMetric M ↦ metricJets h p i j n) :=
    (continuous_apply n).comp ((continuous_apply j).comp
      ((continuous_apply i).comp ((continuous_apply p).comp hJ)))
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, z⟩
  obtain ⟨L, hLz, hLt, hLc⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (hU z.property))
  have hL : ∃ L ∈ chartCompacts p, L ∈ 𝓝 (z : Plane) := ⟨L, ⟨hLc, hLt⟩, hLz⟩
  have hcont : ContinuousAt
      (UniformOnFun.toFun (chartCompacts p) (metricJets g p i j n)) (z : Plane) :=
    ((metricComponent_contDiffOn g p i j).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds (hU z.property))).continuousAt_iteratedFDeriv
      (by simp)
  exact (UniformOnFun.continuousAt_eval₂ hL hcont).comp (x := (g, z))
    ((hC.continuousAt.comp continuousAt_fst).prodMk
      (continuous_subtype_val.continuousAt.comp continuousAt_snd))

private theorem metricMatrix_jointJets (p : M) (K : Set Plane)
    (hU : K ⊆ (extChartAt model p).target) :
    JointJets (F := Matrix (Fin 2) (Fin 2) ℝ) (fun g : SmoothMetric M ↦ fun z ↦
      (fun i j : Fin 2 ↦ metricComponent g p i j z)) K := by
  have h := ((metricComponent_jointJets p 0 0 K hU).prodMk
    (metricComponent_jointJets p 0 1 K hU)).prodMk
      ((metricComponent_jointJets p 1 0 K hU).prodMk (metricComponent_jointJets p 1 1 K hU))
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun a ↦ !![a.1.1, a.1.2; a.2.1, a.2.2]
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact contDiff_fst.fst
    · exact contDiff_fst.snd
    · exact contDiff_snd.fst
    · exact contDiff_snd.snd
  have heq : (fun g : SmoothMetric M ↦ fun z ↦
      φ ((metricComponent g p 0 0 z, metricComponent g p 0 1 z),
        (metricComponent g p 1 0 z, metricComponent g p 1 1 z))) =
      (fun g z i j ↦ metricComponent g p i j z) := by
    funext g z i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [Function.comp_def, heq] using h.comp φ (fun _ _ _ ↦ hφ.contDiffAt)

private theorem det_smooth : ContDiff ℝ ∞ (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
  change ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.det)
  simp only [Matrix.det_fin_two]
  fun_prop

private theorem metricDensity_jointJets (p : M) (K : Set Plane)
    (hU : K ⊆ (extChartAt model p).target) :
    JointJets (fun g : SmoothMetric M ↦ metricDensity g p) K := by
  exact ((metricMatrix_jointJets p K hU).comp Matrix.det
    (fun _ _ _ ↦ det_smooth.contDiffAt)).comp Real.sqrt
    (fun g z hz ↦ Real.contDiffAt_sqrt ((metricComponent_posDef g p (hU hz)).det_pos.ne'))

private theorem inverse_jointJets (p : M) (K : Set Plane)
    (hU : K ⊆ (extChartAt model p).target) :
    JointJets (fun g : SmoothMetric M ↦ coordinateMetricInverse g p) K := by
  let φ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun A ↦ A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0]
  have hφ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0) : ContDiffAt ℝ ∞ φ A := by
    apply (det_smooth.contDiffAt.inv hA).smul
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop
  exact (metricMatrix_jointJets p K hU).comp φ
    (fun g z hz ↦ hφ _ ((metricComponent_posDef g p (hU hz)).det_pos.ne'))

private def matrixOperator : Matrix (Fin 2) (Fin 2) ℝ ≃L[ℝ] (Plane →L[ℝ] Plane) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem coefficient_jointJets (p : M) (K : Set Plane)
    (hU : K ⊆ (extChartAt model p).target) :
    JointJets (fun g : SmoothMetric M ↦ chartEllipticCoefficient g p) K := by
  exact ((metricDensity_jointJets p K hU).prodMk (inverse_jointJets p K hU)).comp
    (fun a ↦ a.1 • matrixOperator a.2)
    (fun _ _ _ ↦ (contDiff_fst.smul (matrixOperator.contDiff.comp contDiff_snd)).contDiffAt)

private theorem compact_eventually_pos {A X : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [CompactSpace X] (f : A × X → ℝ) (hf : Continuous f)
    (a : A) (hpos : ∀ x, 0 < f (a, x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 a, ∀ x, c ≤ f (b, x) := by
  obtain ⟨c, hc, hbound⟩ := isCompact_univ.exists_forall_le'
    (hf.comp ((continuous_const (y := a)).prodMk continuous_id)).continuousOn (fun x _ ↦ hpos x)
  refine ⟨c / 2, half_pos hc, ?_⟩
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := a) (P := fun b x ↦ c / 2 < f (b, x)) (fun x _ ↦ ?_)
  · exact h.mono (fun b hb x ↦ (hb x (mem_univ x)).le)
  · exact hf.continuousAt.eventually (lt_mem_nhds ((half_lt_self hc).trans_le
      (hbound x (mem_univ x))))

private theorem compact_eventually_upper {A X : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [CompactSpace X] (f : A × X → ℝ) (hf : Continuous f)
    (a : A) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ b in 𝓝 a, ∀ x, f (b, x) ≤ D := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf.comp ((continuous_const (y := a)).prodMk continuous_id)).continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := a) (P := fun b x ↦ f (b, x) < max B 0 + 1) (fun x _ ↦ ?_)
  · exact h.mono (fun b hb x ↦ (hb x (mem_univ x)).le)
  · change ∀ᶠ z : A × X in 𝓝 (a, x), f z < max B 0 + 1
    have hb : f (a, x) ≤ max B 0 :=
      ((le_abs_self _).trans (hB x (mem_univ x))).trans (le_max_left B 0)
    exact hf.continuousAt.eventually (gt_mem_nhds (hb.trans_lt (lt_add_one _)))

/-- All finite native coefficient and density jets, and the ellipticity and
density lower bounds, are uniform on a compact chart set for nearby metrics. -/
theorem eventually_uniform_chartEllipticCoefficient_jet_bounds
    (g : SmoothMetric M) (p : M) (K : Set Plane) (hK : IsCompact K)
    (hU : K ⊆ (extChartAt model p).target) (m : ℕ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ h : SmoothMetric M in 𝓝 g, ∀ z ∈ K,
      c ≤ metricDensity h p z ∧ metricDensity h p z ≤ D ∧
      (∀ v : Plane, c * ‖v‖ ^ 2 ≤ inner ℝ (chartEllipticCoefficient h p z v) v) ∧
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k (chartEllipticCoefficient h p) z‖ ≤ D ∧
        ‖iteratedFDeriv ℝ k (metricDensity h p) z‖ ≤ D := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (sphere (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hρ := metricDensity_jointJets p K hU
  have hA := coefficient_jointJets p K hU
  obtain ⟨cρ, hcρ, hρlower⟩ := compact_eventually_pos
    (fun a : SmoothMetric M × K ↦ metricDensity a.1 p a.2) hρ.value g
    (fun z ↦ (metricDensity_pos_and_contDiffOn g p).1 z (hU z.property))
  let Q : SmoothMetric M × (K × sphere (0 : Plane) 1) → ℝ := fun a ↦
    inner ℝ (chartEllipticCoefficient a.1 p a.2.1 a.2.2) a.2.2
  have hQ : Continuous Q := by
    have hproj : Continuous (fun a : SmoothMetric M × (K × sphere (0 : Plane) 1) ↦
        (a.1, a.2.1)) := continuous_fst.prodMk continuous_snd.fst
    have hAc := hA.value.comp hproj
    have hv : Continuous (fun a : SmoothMetric M × (K × sphere (0 : Plane) 1) ↦
        (a.2.2 : Plane)) := continuous_subtype_val.comp continuous_snd.snd
    exact (hAc.clm_apply hv).inner hv
  have hQpos (z : K × sphere (0 : Plane) 1) : 0 < Q (g, z) := by
    have hn : ‖(z.2 : Plane)‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using z.2.property
    exact (chartEllipticCoefficient_properties g p).2.1 z.1 (hU z.1.property) |>.2
      z.2 (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨cA, hcA, hAlower⟩ := compact_eventually_pos Q hQ g hQpos
  have hjet (k : Fin (m + 1)) : ∃ D : ℝ, 0 < D ∧
      ∀ᶠ h : SmoothMetric M in 𝓝 g, ∀ z : K,
        ‖iteratedFDeriv ℝ (k : ℕ) (chartEllipticCoefficient h p) z‖ +
        ‖iteratedFDeriv ℝ (k : ℕ) (metricDensity h p) z‖ ≤ D :=
    compact_eventually_upper _ ((hA.jet k).norm.add (hρ.jet k).norm) g
  choose B hBpos hB using hjet
  let D : ℝ := 1 + ∑ k : Fin (m + 1), B k
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun k _ ↦ (hBpos k).le))
  have hBD (k : Fin (m + 1)) : B k ≤ D := by
    exact (Finset.single_le_sum (fun j _ ↦ (hBpos j).le) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨min cρ cA, D, lt_min hcρ hcA, hD, ?_⟩
  filter_upwards [hρlower, hAlower, eventually_all.mpr hB] with h hhρ hhA hhB
  intro z hz
  have hjetbound (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k (chartEllipticCoefficient h p) z‖ ≤ D ∧
      ‖iteratedFDeriv ℝ k (metricDensity h p) z‖ ≤ D := by
    have hb := (hhB ⟨k, Nat.lt_succ_of_le hk⟩ ⟨z, hz⟩).trans (hBD ⟨k, Nat.lt_succ_of_le hk⟩)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩
  refine ⟨(min_le_left _ _).trans (hhρ ⟨z, hz⟩), ?_, ?_, hjetbound⟩
  · have hd := (hjetbound 0 (Nat.zero_le m)).2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
    exact (le_abs_self _).trans hd
  · intro v
    by_cases hv : v = 0
    · subst v
      simp
    let u : Plane := ‖v‖⁻¹ • v
    have hu : u ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere, dist_zero_right]
      simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hrepr : ‖v‖ • u = v := by
      simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    have hqu := (min_le_right cρ cA).trans (hhA (⟨z, hz⟩, ⟨u, hu⟩))
    have hQrepr : inner ℝ (chartEllipticCoefficient h p z v) v =
        ‖v‖ ^ 2 * inner ℝ (chartEllipticCoefficient h p z u) u := by
      conv_lhs => rw [← hrepr]
      rw [map_smul, real_inner_smul_left, inner_smul_right]
      ring
    rw [hQrepr]
    exact (by simpa only [Q, mul_comm] using
      mul_le_mul_of_nonneg_right hqu (sq_nonneg ‖v‖))

end CriticalPoint
