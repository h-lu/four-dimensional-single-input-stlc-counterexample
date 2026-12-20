module

public import ScalarSTLC.Loops
public import ScalarSTLC.Targets

/-! Exact signed height first, steering second. A zero-displacement word
prepended at the origin makes every total duration exactly T. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

/-- An actual finite word for every point in one neighborhood. -/
theorem run_near (T : ℝ) (hT : 0 < T) : ∀ᶠ p in 𝓝 (0:E), Run T 0 p := by
  obtain ⟨ρ,hρ,hloop⟩ := Loops.interval hT
  obtain ⟨d,H,hd,hh,hsteer⟩ := Steering.targets
  have dt : ∀ᶠ p in 𝓝 (0:E), d p < T/2 :=
    hd.cont.continuousAt.eventually_lt continuousAt_const (by rw [hd.zero]; positivity)
  have hc : Continuous (fun p : E => |p 3 - H p|) :=
    ((proj 3).continuous.sub hh.cont).abs
  have ht : ∀ᶠ p in 𝓝 (0:E), |p 3-H p| < ρ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [hh.zero] using hρ)
  filter_upwards [dt,ht] with p hdt hht
  obtain ⟨l,hl,ha⟩ := hloop _ hht
  have hb : Run (d p) (vec 0 0 0 (p 3 - H p)) p := by
    simpa [Leg.offset,add_sub_cancel] using (hsteer p).translate (p 3-H p)
  exact (ha.trans hb).fill (by linarith)

theorem bang_interior (T : ℝ) (hT : 0 < T) :
    (0 : E) ∈ interior (bangEndpoints X T) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [run_near T hT] with p hp
  exact hp.realizes.toBang

/-- The strengthening at the end of §2. One ball works for both endpoints,
and all connecting controls are finite concatenations of ±1. -/
theorem two_points (T : ℝ) (hT : 0 < T) :
    ∃ ρ > (0 : ℝ), ∀ p ∈ Metric.ball (0:E) ρ, ∀ r ∈ Metric.ball (0:E) ρ,
      ∃ (γ : ℝ → E) (u : ℝ → ℝ), γ 0 = p ∧ γ T = r ∧ Bang T u ∧ Solves X T γ u := by
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp
    (show {p : E | Run (T/2) 0 p} ∈ 𝓝 (0:E) from run_near _ (by positivity))
  refine ⟨ρ,hρ,?_⟩
  intro p hp r hr
  have hn : ‖Leg.reflect p‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four,Leg.reflect]
  have hp' : Leg.reflect p ∈ Metric.ball (0:E) ρ := by
    simpa only [Metric.mem_ball, dist_zero_right, hn] using hp
  have left : Run (T/2) p 0 := by
    simpa [Leg.reflect] using (Run.reverse (hb hp'))
  have both : Run T p r := (left.trans (hb hr)).cast (by ring) rfl rfl
  obtain ⟨γ,u,hu,h₀,he,⟨K,hK⟩,hd⟩ := both.realizes
  rw [← uIcc_of_le hT.le] at hK
  exact ⟨γ,u,h₀,he,hu,hK.absolutelyContinuousOnInterval,
    hu.admissible,(ae_restrict_iff' measurableSet_Icc).mpr hd⟩

theorem reachable_interior (T : ℝ) (hT : 0 < T) :
    (0 : E) ∈ interior (reachable X T) :=
  interior_mono (bang_subset hT.le) (bang_interior T hT)

theorem base_STLC : STLC X :=
  ⟨1,one_pos,fun T ht => reachable_interior T ht.1⟩

end ScalarSTLC
