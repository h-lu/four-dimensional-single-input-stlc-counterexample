module

public import ScalarSTLC.Exclusion
public import ScalarSTLC.Jet

/-! The integral version of the smooth barrier and the strict section estimate.
The main theorem can also use the shorter signed-primitive proof in Lift. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Motion
open Weight

variable {k : ℕ} {ε T a : ℝ} (m : Motion k ε T)

lemma integrable_energy (hT : 0 ≤ T) (a : ℝ) :
    IntervalIntegrable (m.energy a) volume 0 T := by
  have hi : IntervalIntegrable m.u volume 0 T := by
    apply m.ax.intervalIntegrable_deriv.congr_ae
    apply ae_restrict_of_ae_restrict_of_subset (t := Icc 0 T)
    · rw [uIoc_of_le hT]; exact Ioc_subset_Icc_self
    filter_upwards [m.step] with t ht
    exact ht.2.1.deriv
  have hθ : IntervalIntegrable (fun t => θ (m.u t)) volume 0 T :=
    ((intervalIntegrable_const (c := (1:ℝ))).add hi).div_const 2
  have hc : ContinuousOn (fun t => q (m.x t) (m.c t) (m.y t)^2) (uIcc 0 T) := by
    have cx := m.ax.continuousOn
    have cc := m.ac.continuousOn
    have cy := m.ay.continuousOn
    unfold q
    fun_prop
  exact ((hθ.mul_continuousOn hc).div_const 8).add
    ((m.ay.continuousOn.pow 2).intervalIntegrable.const_mul (a^4))

theorem integrated (hT : 0 ≤ T) (hx : m.x T = 0)
    (ha : 0 < a) (ha' : a ≤ 1/16) (hm : ∀ s ∈ Icc 0 T, |m.x s| ≤ a) :
    (∫ t in (0:ℝ)..T, m.energy a t) + ε * (∫ t in (0:ℝ)..T, m.x t^(2*k))
      - 8/3*T^3*a^6*Real.exp (-(1/(2*a^2))) ≤ m.z T := by
  have hi := m.integrable_energy hT a
  have hj := (m.ax.continuousOn.pow (2*k)).intervalIntegrable (μ := volume)
  have h := intervalIntegral.integral_mono_ae_restrict hT (hi.add (hj.const_mul ε))
    (m.lift_ac a).intervalIntegrable_deriv (by
      filter_upwards [m.lift_rate ha ha' hm] with t ht
      obtain ⟨v,hv,hb⟩ := ht
      exact hb.trans_eq hv.deriv.symm)
  rw [intervalIntegral.integral_add hi (hj.const_mul ε),intervalIntegral.integral_const_mul,
    (m.lift_ac a).integral_deriv_eq_sub] at h
  have h0 : m.lift a 0 = 0 := by simp [lift, m.x0, m.z0, F]
  have h₁ : m.lift a T = m.z T + 8/3*δ a^4*a^2*T^3 := by simp [lift,hx,F]
  rw [h0,h₁,delta_four] at h
  simp only [Pi.pow_apply] at h
  linarith only [h]

theorem peak_strict_bound (hε : 0 < ε) (hT : 0 ≤ T) (ht : T ≤ cutoff k ε)
    (hx : m.x T = 0) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hm : ∀ t ∈ Icc 0 T, |m.x t| ≤ |m.x s|) :
    |m.x s|^(2*k+1) * (ε/(2*(2*(k:ℝ)+1))) ≤ m.z T := by
  have hl := m.dx le_rfl hs.1 hs.2
  have hr := m.dx hs.1 hs.2 le_rfl
  simp only [m.x0, sub_zero] at hl
  simp only [hx, zero_sub, abs_neg] at hr
  apply le_trans _ (m.quantitative hε hT (ht.trans (min_le_left _ _)) hx hs hm (by linarith))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := cutoff_bound hε hT ht
  have he : ε/(2*(k:ℝ)+1) = 2*(ε/(2*(2*(k:ℝ)+1))) := by field_simp
  linarith only [he,h]

theorem strict_if_moved (hε : 0 < ε) (hT : 0 ≤ T) (ht : T ≤ cutoff k ε)
    (hx : m.x T = 0) (hmoved : ∃ t ∈ Icc 0 T, m.x t ≠ 0) :
    0 < m.z T := by
  obtain ⟨s,hs,hm,_⟩ := m.peak hT hx
  obtain ⟨t,ht',hne⟩ := hmoved
  have ha := (abs_pos.mpr hne).trans_le (hm t ht')
  exact lt_of_lt_of_le (by positivity) (m.peak_strict_bound hε hT ht hx hs hm)

end Motion

/-- The frozen manuscript's smooth inequality, with its original constants,
for the unperturbed scalar equation. The upper bound a need not be attained. -/
theorem smooth_barrier {T a : ℝ} {p : ℝ → E} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (h0 : p 0 = 0) (hp : Solves X T p u) (hx : p T 0 = 0)
    (ha : 0 < a) (ha' : a ≤ 1/16) (hm : ∀ s ∈ Icc 0 T, |p s 0| ≤ a) :
    (∫ t in (0:ℝ)..T, θ (u t)*q (p t 0) (p t 1) (p t 2)^2 / 8 + a^4*(p t 2)^2)
      - 8/3*T^3*a^6*Real.exp (-(1/(2*a^2))) ≤ p T 3 := by
  have h : Solves (Y 1 0) T p u := by rwa [Y_zero]
  have g := (Motion.ofSolves h0 h).integrated hT hx ha ha' hm
  rw [zero_mul, add_zero] at g
  exact g

end ScalarSTLC
