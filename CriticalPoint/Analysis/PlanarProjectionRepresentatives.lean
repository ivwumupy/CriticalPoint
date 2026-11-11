module

public import CriticalPoint.Analysis.FiniteIrregularLogEnd
import CriticalPoint.Analysis.IsolatedProjectionCenter
import Mathlib.Tactic

/-! Global representatives of the planar projection limits in Proposition 6.8. -/

@[expose] public section
open MeasureTheory Filter Set Metric InnerProductSpace
open scoped Topology ContDiff

namespace CriticalPoint

theorem IsRegularProjectionCenter.mono {U V : Set ℂ} {w a b : ℂ → ℝ} {x : ℂ}
    (hx : IsRegularProjectionCenter U w a b x) (hUV : U ⊆ V) :
    IsRegularProjectionCenter V w a b x := by
  obtain ⟨r, hr, hsub, h⟩ := hx
  exact ⟨r, hr, hsub.trans hUV, h⟩

theorem projection_regular_on_disk {U : Set ℂ} {w a b W A B : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hsub : closedBall c r ⊆ U) (hW : HarmonicOnNhd W (ball c r))
    (hcW : ContDiffOn ℝ ∞ W (ball c r)) (hcA : ContDiffOn ℝ ∞ A (ball c r))
    (hcB : ContDiffOn ℝ ∞ B (ball c r))
    (hew : W =ᵐ[volume.restrict (ball c r)] w) (hea : A =ᵐ[volume.restrict (ball c r)] a)
    (heb : B =ᵐ[volume.restrict (ball c r)] b) :
    ∀ x ∈ ball c r, IsRegularProjectionCenter U w a b x := by
  intro x hx
  obtain ⟨t, ht, htx⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have hs := ball_subset_closedBall.trans htx
  exact ⟨t, ht, htx.trans (ball_subset_closedBall.trans hsub), W, A, B,
    fun y hy ↦ hW y (hs hy), hcW.mono hs, hcA.mono hs, hcB.mono hs,
    ae_restrict_of_ae_restrict_of_subset hs hew, ae_restrict_of_ae_restrict_of_subset hs hea,
    ae_restrict_of_ae_restrict_of_subset hs heb⟩

theorem open_setOf_regular_projection_centers (U : Set ℂ) (w a b : ℂ → ℝ) :
    IsOpen {x | IsRegularProjectionCenter U w a b x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r, hr, hsub, W, A, B, hW, hcW, hcA, hcB, hew, hea, heb⟩
  exact mem_of_superset (ball_mem_nhds x hr)
    (projection_regular_on_disk hsub hW hcW hcA hcB hew hea heb)

/-- The exceptional set for a solution of the planar limit equations is finite in
every bounded disk. The same set works simultaneously for all disks. -/
theorem projection_irregular_finite_on_closedBall {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hdata : ∀ r > 0, WeakLogEndSystem ⟨ball 0 r, isOpen_ball⟩ w a b G 0)
    (hE : ∀ r > 0, ∃ C : ℝ, ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball 0 r ∩ {x | |w x| < (m : ℝ)}) ∧
      (∫ x in ball 0 r ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) (t : ℝ) :
    ({x | ¬ IsRegularProjectionCenter univ w a b x} ∩ closedBall 0 t).Finite := by
  let r := max t 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : t < r := by dsimp [r]; linarith [le_max_left t 0]
  have h := hdata r hr
  obtain ⟨C, hC⟩ := hE r hr
  have hfin := finite_irregular_projection_centers (Ω := ⟨ball 0 r, isOpen_ball⟩)
    measure_ball_lt_top h.hw h.hG h.ha h.hb
    h.hunit h.hgradw h.hgrada h.hgradb hC
  exact hfin.subset fun x hx ↦ ⟨closedBall_subset_ball ht hx.2, fun h ↦ hx.1 (h.mono (subset_univ _))⟩

private theorem glue_regular_real {R : Set ℂ} (f : ℂ → ℝ) (U : R → Set ℂ) (F : R → ℂ → ℝ)
    (hop : ∀ i, IsOpen (U i)) (hmem : ∀ i : R, (i : ℂ) ∈ U i)
    (hsub : ∀ i, U i ⊆ R) (hc : ∀ i, ContinuousOn (F i) (U i))
    (he : ∀ i, F i =ᵐ[volume.restrict (U i)] f) :
    ∃ g : ℂ → ℝ, g =ᵐ[volume] f ∧ ∀ i, EqOn g (F i) (U i) := by
  classical
  let g (x : ℂ) := if h : x ∈ R then F ⟨x,h⟩ x else f x
  have hlocal (i : R) : EqOn g (F i) (U i) := by
    intro x hx
    have hr := hsub i hx
    let j : R := ⟨x,hr⟩
    have hj : F j =ᵐ[volume.restrict (U i ∩ U j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he j)
    have hi : F i =ᵐ[volume.restrict (U i ∩ U j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he i)
    have heq := hj.trans hi.symm
    simp only [g, dite_eq_left hr]
    exact (volume : Measure ℂ).eqOn_open_of_ae_eq heq ((hop i).inter (hop j))
      ((hc j).mono inter_subset_right) ((hc i).mono inter_subset_left) ⟨hx, hmem j⟩
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hop
  have hbig : (⋃ i ∈ s, U i) = R := hcover.trans (Subset.antisymm (iUnion_subset hsub)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩))
  have hloc : ∀ i, g =ᵐ[volume.restrict (U i)] f := by
    intro i
    filter_upwards [ae_restrict_mem (μ := volume) (hop i).measurableSet, he i] with x hx heq
    exact (hlocal i hx).trans heq
  have hR : g =ᵐ[volume.restrict R] f := by
    rw [← hbig]
    exact (ae_restrict_biUnion_iff U hs (fun x ↦ g x = f x)).mpr fun i _ ↦ hloc i
  have hopR : IsOpen R := hbig ▸ isOpen_biUnion fun i _ ↦ hop i
  refine ⟨g, ?_, hlocal⟩
  filter_upwards [(ae_restrict_iff' hopR.measurableSet).mp hR] with x hx
  by_cases h : x ∈ R
  · exact hx h
  · simp [g,h]

/-- The weak functions have common a.e. representatives, smooth off the exceptional
set with harmonic scalar there. -/
theorem exists_planar_regular_representatives (w a b : ℂ → ℝ) :
    let R := {x | IsRegularProjectionCenter univ w a b x}
    ∃ W A B : ℂ → ℝ, W =ᵐ[volume] w ∧ A =ᵐ[volume] a ∧ B =ᵐ[volume] b ∧
      HarmonicOnNhd W R ∧ ContDiffOn ℝ ∞ W R ∧ ContDiffOn ℝ ∞ A R ∧ ContDiffOn ℝ ∞ B R := by
  classical
  let R := {x | IsRegularProjectionCenter univ w a b x}
  choose r hr hsub F α β hF hcF hcα hcβ heF heα heβ using
    (fun i : R ↦ (show IsRegularProjectionCenter univ w a b i from i.property))
  let U (i : R) := ball (i : ℂ) (r i)
  have hop (i : R) : IsOpen (U i) := isOpen_ball
  have hmem (i : R) : (i : ℂ) ∈ U i := mem_ball_self (hr i)
  have hR (i : R) : U i ⊆ R :=
    projection_regular_on_disk (hsub i) (hF i) (hcF i) (hcα i) (hcβ i) (heF i) (heα i) (heβ i)
  obtain ⟨W, hw, hW⟩ := glue_regular_real w U F hop hmem hR (fun i ↦ (hcF i).continuousOn) heF
  obtain ⟨A, ha, hA⟩ := glue_regular_real a U α hop hmem hR (fun i ↦ (hcα i).continuousOn) heα
  obtain ⟨B, hb, hB⟩ := glue_regular_real b U β hop hmem hR (fun i ↦ (hcβ i).continuousOn) heβ
  have hsmooth (f : ℂ → ℝ) (f' : R → ℂ → ℝ) (h : ∀ i, EqOn f (f' i) (U i))
      (hc : ∀ i, ContDiffOn ℝ ∞ (f' i) (U i)) : ContDiffOn ℝ ∞ f R := by
    intro x hx
    let i : R := ⟨x,hx⟩
    exact (((hc i).congr (h i)).contDiffAt ((hop i).mem_nhds (hmem i))).contDiffWithinAt
  refine ⟨W, A, B, hw, ha, hb, ?_, hsmooth W F hW hcF, hsmooth A α hA hcα, hsmooth B β hB hcβ⟩
  intro x hx
  let i : R := ⟨x,hx⟩
  exact (harmonicAt_congr_nhds ((hW i).eventuallyEq_of_mem ((hop i).mem_nhds (hmem i)))).mpr
    (hF i x (hmem i))

private theorem negative_log_pole_on_open
    {w a b W : ℂ → ℝ} {G : ℂ → ℂ} {U : TopologicalSpace.Opens ℂ} {p : ℂ}
    (d : WeakLogEndSystem U w a b G 0) (hpU : p ∈ U)
    (hfin : {x ∈ (U : Set ℂ) | ¬ IsRegularProjectionCenter U w a b x}.Finite)
    (hp : ¬ IsRegularProjectionCenter univ w a b p) (hw : W =ᵐ[volume] w)
    (hW : ContDiffOn ℝ ∞ W {x | IsRegularProjectionCenter univ w a b x}) :
    ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
      W =ᶠ[𝓝[≠] p] (fun z ↦ -Real.log ‖z - p‖ + ψ z) := by
  let R := {x | IsRegularProjectionCenter univ w a b x}
  obtain ⟨r, hr, _, ψ, hψ, hhar, hlocal⟩ :=
    exists_negative_log_expansion_of_finite_irregular_centers_at p d contDiffOn_const hpU hfin
      (fun hx ↦ hp (hx.mono (subset_univ _)))
  obtain ⟨s, hs, _, hreg⟩ := exists_isolated_projection_disk hpU hfin
  let q := min r s
  have hq : 0 < q := lt_min hr hs
  let V := ball p q \ {p}
  have ho : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hVR : V ⊆ R := fun x hx ↦ (hreg x (ball_subset_ball (show q ≤ 3*s by
    linarith [min_le_right r s]) hx.1) hx.2).mono (subset_univ _)
  have hVr : V ⊆ ball p r := sdiff_subset.trans (ball_subset_ball (min_le_left ..))
  have hWw : W =ᵐ[volume.restrict V] w := ae_restrict_of_ae hw
  have he : W =ᵐ[volume.restrict V] (fun z ↦ -Real.log ‖z - p‖ + ψ z) :=
    hWw.trans (ae_restrict_of_ae_restrict_of_subset hVr hlocal)
  have hc : ContinuousOn (fun z : ℂ ↦ -Real.log ‖z - p‖ + ψ z) V :=
    ((continuous_id.sub continuous_const).norm.continuousOn.log
      (fun z hz ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2))).neg.add hψ.continuous.continuousOn
  have heq := (volume : Measure ℂ).eqOn_open_of_ae_eq he ho (hW.continuousOn.mono hVR) hc
  refine ⟨ψ, hhar p (mem_ball_self hr), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hq), self_mem_nhdsWithin]
    with z hz hn using heq ⟨hz, hn⟩

/-- The geometric conclusion of Proposition 6.8 from the local weak projection
equations and their truncated gradient budgets. -/
theorem exists_planar_log_pole_representative {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (hdata : ∀ r > 0, WeakLogEndSystem ⟨ball 0 r, isOpen_ball⟩ w a b G 0)
    (hE : ∀ r > 0, ∃ C : ℝ, ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball 0 r ∩ {x | |w x| < (m : ℝ)}) ∧
      (∫ x in ball 0 r ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ (W : ℂ → ℝ) (D : Set ℂ), W =ᵐ[volume] w ∧
      (∀ t : ℝ, (D ∩ closedBall 0 t).Finite) ∧ HarmonicOnNhd W Dᶜ ∧
      ∀ p ∈ D, ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
        W =ᶠ[𝓝[≠] p] (fun z ↦ -Real.log ‖z - p‖ + ψ z) := by
  classical
  let R := {x | IsRegularProjectionCenter univ w a b x}
  obtain ⟨W, _, _, hw, _, _, hh, hW, _, _⟩ := exists_planar_regular_representatives w a b
  refine ⟨W, Rᶜ, hw, projection_irregular_finite_on_closedBall hdata hE,
    (by simpa [R] using hh), ?_⟩
  intro p hp
  let t := ‖p‖ + 1
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 t, isOpen_ball⟩
  have ht : 0 < t := by dsimp [t]; positivity
  have hpU : p ∈ U := by change dist p 0 < ‖p‖ + 1; simp
  have d := hdata t ht
  obtain ⟨_, hC⟩ := hE t ht
  have hfin := finite_irregular_projection_centers (Ω := U) measure_ball_lt_top d.hw d.hG
    d.ha d.hb d.hunit d.hgradw d.hgrada d.hgradb hC
  exact negative_log_pole_on_open d hpU hfin hp hw hW

/-- The description of the limit needed to compare its unit and double disk
means follows from the equations and the energy budget on the radius-three disk. -/
theorem exists_log_pole_representative_on_two_disk {w a b : ℂ → ℝ} {G : ℂ → ℂ}
    (d : WeakLogEndSystem ⟨ball 0 3, isOpen_ball⟩ w a b G 0)
    {C : ℝ} (hC : ∀ m : ℕ, 0 < m →
      IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball 0 3 ∩ {x | |w x| < (m : ℝ)}) ∧
      (∫ x in ball 0 3 ∩ {x | |w x| < (m : ℝ)}, ‖G x‖ ^ 2) ≤ C * (m : ℝ)) :
    ∃ (W : ℂ → ℝ) (D : Set ℂ), W =ᵐ[volume] w ∧ D.Finite ∧
      HarmonicOnNhd W (closedBall 0 2 \ D) ∧
      ∀ p ∈ D, ∃ ψ : ℂ → ℝ, HarmonicAt ψ p ∧
        W =ᶠ[𝓝[≠] p] (fun z ↦ -Real.log ‖z - p‖ + ψ z) := by
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 3, isOpen_ball⟩
  let R := {x | IsRegularProjectionCenter univ w a b x}
  let D := (U : Set ℂ) \ R
  have hfin := finite_irregular_projection_centers (Ω := U) measure_ball_lt_top
    d.hw d.hG d.ha d.hb d.hunit d.hgradw d.hgrada d.hgradb hC
  obtain ⟨W, _, _, hw, _, _, hh, hW, _, _⟩ := exists_planar_regular_representatives w a b
  refine ⟨W, D, hw, hfin.subset (fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 (h.mono (subset_univ _))⟩),
    hh.mono (fun x hx ↦ ?_), fun p hp ↦ negative_log_pole_on_open d hp.1 hfin hp.2 hw hW⟩
  exact of_not_not fun h ↦ hx.2 ⟨closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) hx.1, h⟩

end CriticalPoint
