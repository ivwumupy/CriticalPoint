module

public import CriticalPoint.Analysis.RescaledOscillation
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-! Strict peaks forced by the uniform angular asymptotics in Corollary 6.11. -/

public section
open Filter Metric Set
open scoped Topology Manifold ContDiff
namespace CriticalPoint

private abbrev Directions := sphere (0 : Plane) 1

private theorem extend_phase_on_superlevel {A ψ : Directions → ℝ} (hA : Continuous A)
    (hψ : ContinuousOn ψ {θ | A θ ≠ 0}) {H : ℝ} (hH : 0 < H) :
    ∃ P : C(Plane, ℝ), ∀ θ : Directions, H / 2 ≤ |A θ| → P (θ : Plane) = ψ θ := by
  let K := {θ : Directions | H / 2 ≤ |A θ|}
  have hK : IsClosed K := isClosed_le continuous_const hA.abs
  have hKsub : K ⊆ {θ | A θ ≠ 0} := by
    intro θ h hz
    change H / 2 ≤ |A θ| at h
    rw [hz, abs_zero] at h
    linarith
  let p : C(K, ℝ) := ⟨_, (hψ.mono hKsub).domRestrict⟩
  have hi := isClosed_sphere.isClosedEmbedding_subtypeVal.comp hK.isClosedEmbedding_subtypeVal
  obtain ⟨P, hP⟩ := p.exists_extension' hi
  exact ⟨P, fun θ hθ ↦ congrFun hP ⟨θ, hθ⟩⟩

private noncomputable def radialClamp (x : Plane) : Plane := (max 1 ‖x‖)⁻¹ • x

private theorem continuous_radialClamp : Continuous radialClamp := by
  have h : Continuous (fun x : Plane ↦ (max 1 ‖x‖)⁻¹) :=
    (continuous_const.max continuous_norm).inv₀ fun x ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖x‖)).ne'
  exact h.smul continuous_id

private theorem radialClamp_mem (x : Plane) : radialClamp x ∈ closedBall (0 : Plane) 1 := by
  rw [mem_closedBall, dist_zero_right, radialClamp, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_max_of_le_left zero_le_one)), inv_mul_eq_div]
  exact (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).mpr (le_max_right _ _)

private theorem radialClamp_ray (θ : Directions) {r : ℝ} (hr : 1 ≤ r) :
    radialClamp (r • (θ : Plane)) = θ := by
  have hθ := mem_sphere_zero_iff_norm.mp θ.property
  simp [radialClamp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr),
    hθ, max_eq_right hr, smul_smul, (zero_lt_one.trans_le hr).ne']

private theorem peak_comparison {H rp rb up ub : ℝ} (hH : 0 < H)
    (hp : 0 < rp) (hb : 0 < rb) (hcomp : rp ≤ 2 * rb)
    (hpeak : 11 * H / 12 < √rp * |up|) (hbound : √rb * |ub| < 7 * H / 12) :
    |ub| < |up| := by
  have hs : √rp ≤ 3 / 2 * √rb := by
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hb.le,
      Real.sqrt_nonneg rp, Real.sqrt_nonneg rb, sq_nonneg (√rp - 3 / 2 * √rb)]
  by_contra h
  have hle := mul_le_mul hs (le_of_not_gt h) (abs_nonneg up)
    (by positivity : 0 ≤ 3 / 2 * √rb)
  linarith

/-- A nonzero uniform leading angular cosine gives as many disjoint bounded
open peak regions as requested. The amplitude absorbs the constant √(2/π)
and the phase absorbs the fixed shift −π/4 in (6.9). -/
theorem exists_disjoint_peaks_of_uniform_angular_asymptotic
    (U : Plane → ℝ) (A ψ : sphere (0 : Plane) 1 → ℝ)
    (hA : Continuous A) (hne : ∃ θ, A θ ≠ 0) (hψ : ContinuousOn ψ {θ | A θ ≠ 0})
    (hasym : ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ θ : sphere (0 : Plane) 1,
      |√r * U (r • (θ : Plane)) - A θ * Real.cos (r + ψ θ)| < ε) (k : ℕ) :
    ∃ Ω : Fin k → Set Plane, (∀ i, IsOpen (Ω i)) ∧ (∀ i, IsCompact (closure (Ω i))) ∧
      (Pairwise fun i j ↦ Disjoint (Ω i) (Ω j)) ∧
      ∀ i, ∃ z ∈ Ω i, ∀ y ∈ frontier (Ω i), |U y| < |U z| := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hne
  let H := |A θ₀|
  have hH : 0 < H := abs_pos.mpr hθ₀
  obtain ⟨P, hP⟩ := extend_phase_on_superlevel hA hψ hH
  let phase (x : Plane) := P (radialClamp x)
  let F (x : Plane) := ‖x‖ + phase x
  have hF : Continuous F := continuous_norm.add (P.continuous.comp continuous_radialClamp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hphase (x : Plane) : |phase x| ≤ B := hB _ (radialClamp_mem x)
  have hθmem (θ : Directions) : (θ : Plane) ∈ closedBall 0 1 :=
    sphere_subset_closedBall θ.property
  have hPB (θ : Directions) : |P (θ : Plane)| ≤ B := hB _ (hθmem θ)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hPB θ₀)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hasym (H / 12) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt ((|R| + 4 * B + 2 * Real.pi + 2) / (2 * Real.pi))
  have hN' := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hN
  let n (i : Fin k) := N + i.val
  let L (i : Fin k) : ℝ := (n i : ℝ) * (2 * Real.pi)
  have hL (i : Fin k) : |R| + 4 * B + 2 * Real.pi + 2 < L i :=
    hN'.trans_le (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right N i.val) (by positivity))
  let Ω (i : Fin k) := F ⁻¹' Ioo (L i - Real.pi / 2) (L i + Real.pi / 2)
  have ho (i : Fin k) : IsOpen (Ω i) := isOpen_Ioo.preimage hF
  have hcl (i : Fin k) : closure (Ω i) ⊆ F ⁻¹' Icc (L i - Real.pi / 2) (L i + Real.pi / 2) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage hF)
  refine ⟨Ω, ho, ?_, ?_, ?_⟩
  · intro i
    apply (isCompact_closedBall (0 : Plane) (L i + Real.pi / 2 + B)).of_isClosed_subset isClosed_closure
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    have hh := (hcl i hy).2
    change ‖y‖ + phase y ≤ _ at hh
    linarith [(abs_le.mp (hphase y)).1]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    change L i - _ < F y ∧ F y < L i + _ at hi
    change L j - _ < F y ∧ F y < L j + _ at hj
    have hsep {a b : Fin k} (hab : a < b) : L a + 2 * Real.pi ≤ L b := by
      have hn : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast (show n a + 1 ≤ n b by dsimp [n]; omega)
      dsimp only [L]
      nlinarith [Real.pi_pos]
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hsep h, Real.pi_pos]
    · linarith [hsep h, Real.pi_pos]
  · intro i
    let rp := L i - P (θ₀ : Plane)
    let peak := rp • (θ₀ : Plane)
    have hp1 : 1 ≤ rp := by dsimp [rp]; linarith [(hPB θ₀).trans' (le_abs_self _), hL i, abs_nonneg R, Real.pi_pos]
    have hpR : R ≤ rp := by dsimp [rp]; linarith [(hPB θ₀).trans' (le_abs_self _), hL i, le_abs_self R, Real.pi_pos]
    have hpθ : phase peak = P (θ₀ : Plane) := congrArg P (radialClamp_ray θ₀ hp1)
    have hpNorm : ‖peak‖ = rp := by
      simp [peak, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hp1),
        mem_sphere_zero_iff_norm.mp θ₀.property]
    have hFp : F peak = L i := by dsimp only [F]; rw [hpNorm, hpθ]; dsimp [rp]; ring
    have hpeq : rp + ψ θ₀ = L i := by
      rw [← hP θ₀ (by change H / 2 ≤ H; linarith)]; dsimp [rp]; ring
    have hlarge : 11 * H / 12 < √rp * |U peak| := by
      have hh := hR rp hpR θ₀
      rw [hpeq, Real.cos_nat_mul_two_pi, mul_one] at hh
      have hb := (abs_abs_sub_abs_le_abs_sub (√rp * U peak) (A θ₀)).trans_lt hh
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
      linarith [(abs_lt.mp hb).1, show |A θ₀| = H from rfl]
    refine ⟨peak, ?_, ?_⟩
    · change L i - _ < F peak ∧ F peak < L i + _
      rw [hFp]
      constructor <;> linarith [Real.pi_pos]
    · intro y hy
      have hclosed := hcl i (frontier_subset_closure hy)
      have hnot : y ∉ Ω i := by simpa [(ho i).interior_eq] using hy.2
      have hend : F y = L i - Real.pi / 2 ∨ F y = L i + Real.pi / 2 := by
        by_contra! h
        exact hnot ⟨lt_of_le_of_ne hclosed.1 (Ne.symm h.1), lt_of_le_of_ne hclosed.2 h.2⟩
      have hlo := hclosed.1
      change L i - Real.pi / 2 ≤ ‖y‖ + phase y at hlo
      have hy1 : 1 ≤ ‖y‖ := by linarith [(abs_le.mp (hphase y)).2, hL i, Real.pi_pos, abs_nonneg R]
      have hyR : R ≤ ‖y‖ := by linarith [(abs_le.mp (hphase y)).2, hL i, Real.pi_pos, le_abs_self R]
      have hypos : 0 < ‖y‖ := zero_lt_one.trans_le hy1
      let θ : Directions := ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']⟩
      have hrad : ‖y‖ • (θ : Plane) = y := by simp [θ, smul_smul, hypos.ne']
      have hphaseθ : phase y = P (θ : Plane) := by
        simpa only [hrad] using congrArg P (radialClamp_ray θ hy1)
      have hcos : |A θ * Real.cos (‖y‖ + ψ θ)| ≤ H / 2 := by
        by_cases hθ : H / 2 ≤ |A θ|
        · have hsame : ‖y‖ + ψ θ = F y := by rw [← hP θ hθ, ← hphaseθ]
          rw [hsame]
          have hs : Real.sin (L i) = 0 := by
            simpa only [L, sub_zero, Real.sin_zero, neg_zero] using
              Real.sin_nat_mul_two_pi_sub 0 (n i)
          rcases hend with h | h <;> rw [h] <;> simp [Real.cos_add_pi_div_two,
            Real.cos_sub_pi_div_two, hs] <;> positivity
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (le_of_not_ge hθ)
      have hsmall : √‖y‖ * |U y| < 7 * H / 12 := by
        have he := hR ‖y‖ hyR θ
        rw [hrad] at he
        have h := (abs_abs_sub_abs_le_abs_sub (√‖y‖ * U y) _).trans_lt he
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
        linarith [(abs_lt.mp h).2]
      have hcomp : rp ≤ 2 * ‖y‖ := by
        dsimp [rp]
        linarith [(abs_le.mp (hPB θ₀)).1, (abs_le.mp (hphase y)).2, hL i, abs_nonneg R, Real.pi_pos]
      exact peak_comparison hH (zero_lt_one.trans_le hp1) hypos hcomp hlarge hsmall

/-- Corollary 6.11. A locally uniform wavelength limit satisfying (6.9)
is incompatible with the common finite critical count of Proposition 6.10. -/
theorem false_of_uniform_angular_asymptotic_of_rescaled_limit
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {u : ℕ → M → ℝ} (hu : ∀ j, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u j))
    {N : ℕ} (hN : ∀ j, (criticalSet (u j)).encard ≤ N)
    (Φ : ℕ → PartialDiffeomorph model model Plane M ∞)
    (hdom : ∀ K : Set Plane, IsCompact K → ∀ᶠ j in atTop, K ⊆ (Φ j).source)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (fun j ↦ u j ∘ Φ j) U atTop K)
    (A ψ : sphere (0 : Plane) 1 → ℝ) (hA : Continuous A) (hne : ∃ θ, A θ ≠ 0)
    (hψ : ContinuousOn ψ {θ | A θ ≠ 0})
    (hasym : ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ θ : sphere (0 : Plane) 1,
      |√r * U (r • (θ : Plane)) - A θ * Real.cos (r + ψ θ)| < ε) : False := by
  obtain ⟨Ω, ho, hc, hd, hp⟩ := exists_disjoint_peaks_of_uniform_angular_asymptotic U A ψ
    hA hne hψ hasym (N + 1)
  exact (Nat.not_succ_le_self N) (disjoint_peaks_le_critical_bound hu hN Φ Ω ho hc hd
    (fun i ↦ hdom _ (hc i)) hU (fun i ↦ hlim _ (hc i)) hp)

end CriticalPoint
