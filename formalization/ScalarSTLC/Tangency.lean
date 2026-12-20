module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

/-!
# Approximation by finite compositions

A short tangency criterion. The distance to S is compared, at each t, with the
distance to a test curve through a nearest point of the closure. This gives a
one-sided slope bound even when the distance itself is not differentiable.
Gronwall then keeps the reference curve in the closure. No closure is taken
in the definition of the controlled endpoints.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ScalarSTLC

theorem follows_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {S : Set V} {L : ℝ} (hL : 0 ≤ L) (p : ℝ → V) (v : ℝ × V → V)
    (h0 : p 0 ∈ S) (hv : ContDiff ℝ 1 v)
    (hp : ∀ t, HasDerivAt p (v (t,p t)) t)
    (test : ∀ t ∈ Ico 0 L, ∀ y ∈ closure S, ∃ g : ℝ → V,
      g t = y ∧ HasDerivAt g (v (t,y)) t ∧ ∀ r ≥ t, g r ∈ closure S) :
    p L ∈ closure S := by
  have hne : S.Nonempty := ⟨p 0,h0⟩
  let f := fun t => infDist (p t) S
  have hc : Continuous p := continuous_iff_continuousAt.mpr (fun t => (hp t).continuousAt)
  have hf : Continuous f := (continuous_infDist_pt S).comp hc
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn hc.continuousOn
  have hr := hR 0 ⟨le_rfl,hL⟩
  have hr₀ := (norm_nonneg _).trans hr
  obtain ⟨K,hK⟩ := hv.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc 0 L).prod (convex_closedBall (0 : V) (3*R)))
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  have slope (t : ℝ) (ht : t ∈ Ico 0 L) (r : ℝ) (h : (K : ℝ)*f t < r) :
      ∃ᶠ z in 𝓝[>] t, (z-t)⁻¹ * (f z - f t) < r := by
    obtain ⟨y,hy,hmin⟩ := exists_mem_closure_infDist_eq_dist hne (p t)
    obtain ⟨g,hg,hg',hgS⟩ := test t ht y hy
    have hti : t ∈ Icc 0 L := ⟨ht.1,ht.2.le⟩
    have hpt := hR t hti
    have hpb : p t ∈ closedBall (0:V) (3*R) := by
      rw [mem_closedBall,dist_zero_right]; linarith
    have hyb : y ∈ closedBall (0:V) (3*R) := by
      have hb : dist (p t) y ≤ dist (p t) (p 0) :=
        hmin ▸ infDist_le_dist_of_mem h0
      rw [mem_closedBall,dist_zero_right]
      have htri := dist_triangle y (p t) 0
      rw [dist_comm y (p t),dist_zero_right,dist_zero_right] at htri
      linarith [dist_le_norm_add_norm (p t) (p 0)]
    have hd : ‖v (t,p t) - v (t,y)‖ < r := by
      have hb := hK.dist_le_mul (t,p t) ⟨hti,hpb⟩ (t,y) ⟨hti,hyb⟩
      rw [dist_prod_same_left, dist_eq_norm, ← hmin] at hb
      exact hb.trans_lt h
    have hder := ((hp t).fun_sub hg').hasDerivWithinAt (s := Ici t)
    have hfreq := hder.liminf_right_slope_norm_le hd
    apply (hfreq.and_eventually (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] t, t < z)).mono
    rintro z ⟨hz,hzt⟩
    have hle : f z ≤ ‖p z - g z‖ := by
      unfold f
      rw [← infDist_closure, ← dist_eq_norm]
      exact infDist_le_dist_of_mem (hgS z hzt.le)
    have he : f t = ‖p t - g t‖ := by rw [hg, ← dist_eq_norm]; exact hmin
    rw [he]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hle le_rfl)
      (inv_nonneg.mpr (sub_nonneg.mpr hzt.le))).trans_lt hz
  have hm := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => (K:ℝ)*f t)
    (K := K) (δ := 0) (ε := 0) (a := 0) (b := L) hf.continuousOn slope
    (infDist_zero_of_mem h0).le (by intro t _; simp) L ⟨hL,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hm
  exact (mem_closure_iff_infDist_zero hne).mpr (le_antisymm hm infDist_nonneg)

end ScalarSTLC
