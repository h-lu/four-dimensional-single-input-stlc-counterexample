module

public import ScalarSTLC.Density

/-! From the smooth barrier to the peak comparison. Only the a.e. equation
and absolute continuity of the coordinates are used. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Motion
open Weight

variable {k : ℕ} {ε T a : ℝ} (m : Motion k ε T)

/-- The last term is a primitive of the loss bound 8 δ⁴ a² t². -/
def lift (a t : ℝ) :=
  m.z t + F (δ a) (m.x t) (m.y t) + (8/3)*δ a^4*a^2*t^3

lemma lift_ac (a : ℝ) : AbsolutelyContinuousOnInterval (m.lift a) 0 T := by
  have hw := AC.comp (smooth (δ a)) m.ax
  have hf : AbsolutelyContinuousOnInterval (fun t => F (δ a) (m.x t) (m.y t)) 0 T :=
    (m.ax.neg.mul hw).mul (AC.pow m.ay 2)
  exact (m.az.add hf).add (show ContDiff ℝ 1
    (fun t : ℝ => (8/3)*δ a^4*a^2*t^3) by fun_prop).contDiffOn.absolutelyContinuousOnInterval

def energy (a t : ℝ) :=
  θ (m.u t)*q (m.x t) (m.c t) (m.y t)^2 / 8 + a^4*m.y t^2

lemma energy_nonneg {t : ℝ} (hu : |m.u t| ≤ 1) (a : ℝ) : 0 ≤ m.energy a t := by
  have hθ : 0 ≤ θ (m.u t) := by unfold θ; linarith [(abs_le.mp hu).1]
  unfold energy
  positivity

lemma lift_rate (ha : 0 < a) (ha' : a ≤ 1/16) (hm : ∀ s ∈ Icc 0 T, |m.x s| ≤ a) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∃ v : ℝ, HasDerivAt (m.lift a) v t ∧
        m.energy a t + ε*m.x t^(2*k) ≤ v := by
  filter_upwards [m.step, ae_restrict_mem measurableSet_Icc] with t h ht
  obtain ⟨hu,hx,_,hy,hz⟩ := h
  have hf := F_deriv (δ_pos ha) hx hy
  have hp := ((hasDerivAt_id' t).pow 3).const_mul ((8/3)*δ a^4*a^2)
  refine ⟨_, (hz.fun_add hf).fun_add hp, ?_⟩
  have hb := density ha ha' (hm t ht) hu (m.c t) (m.y t)
  have hc : m.c t ^ 2 ≤ (2*a*t)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (m.c_bound hm ht) 2
  have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*δ a^4 by positivity)
  norm_num [energy]
  linarith only [hb,hd]

/-- A signed primitive replaces integration of the triangular lower envelope.
At a peak the sign can be chosen retrospectively. -/
lemma lift_compare (ha : 0 < a) (ha' : a ≤ 1/16) (hm : ∀ s ∈ Icc 0 T, |m.x s| ≤ a)
    (hε : 0 ≤ ε) {l r σ : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T)
    (hσ : |σ| ≤ 1) :
    m.lift a l - σ*ε/(2*(k:ℝ)+1)*m.x l^(2*k+1) ≤
      m.lift a r - σ*ε/(2*(k:ℝ)+1)*m.x r^(2*k+1) := by
  let B := σ*ε/(2*(k:ℝ)+1)
  have hpow := (AC.pow m.ax (2*k+1)).const_mul B
  apply AC.compare ((m.lift_ac a).sub hpow) hl hlr hr
  filter_upwards [m.step, m.lift_rate ha ha' hm] with t h hd
  obtain ⟨v,hv,hv'⟩ := hd
  have hp : HasDerivAt (fun s => B * m.x s ^ (2*k+1)) (σ*m.u t*(ε*m.x t^(2*k))) t := by
    convert ((h.2.1.pow (2*k+1)).const_mul B) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat, B]
    field_simp
  rw [(hv.sub hp).deriv]
  have hu : σ*m.u t ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans h.1
  have hn := mul_nonneg hε ((even_two_mul k).pow_nonneg (m.x t))
  exact sub_nonneg.mpr ((mul_le_of_le_one_left hn hu).trans
    ((le_add_of_nonneg_left (m.energy_nonneg h.1 a)).trans hv'))

lemma sign_pow (x : ℝ) (k : ℕ) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ σ*x^(2*k+1) = |x|^(2*k+1) := by
  rcases le_total 0 x with hx|hx
  · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg hx]⟩
  · refine ⟨-1, by norm_num, ?_⟩
    rw [abs_of_nonpos hx, pow_succ, pow_succ, (even_two_mul k).neg_pow]
    ring

theorem peak_inequality (hε : 0 ≤ ε) (hx : m.x T = 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) (hm : ∀ t ∈ Icc 0 T, |m.x t| ≤ a)
    (heq : |m.x s| = a) (ha : 0 < a) (ha' : a ≤ 1/16) :
    ε/(2*(k:ℝ)+1)*a^(2*k+1) - (8/3)*δ a^4*a^2*T^3 ≤ m.z T := by
  obtain ⟨σ,hσ,he⟩ := sign_pow (m.x s) k
  rw [heq] at he
  have h₁ := m.lift_compare ha ha' hm hε le_rfl hs.1 hs.2 hσ
  have h₂ := m.lift_compare ha ha' hm hε hs.1 hs.2 le_rfl (σ := 0) (by norm_num)
  have h0 : m.lift a 0 = 0 := by simp [lift, m.x0, m.z0, F]
  have hT : m.lift a T = m.z T + (8/3)*δ a^4*a^2*T^3 := by simp [lift, hx, F]
  simp only [h0,m.x0,zero_pow (Nat.succ_ne_zero _),mul_zero,sub_zero] at h₁
  simp only [hT,zero_mul,zero_div,sub_zero] at h₂
  rw [← he]
  rw [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁,h₂]

lemma flat (hT : 0 ≤ T) (hε : 0 ≤ ε) (hx : ∀ t ∈ Icc 0 T, m.x t = 0) :
    0 ≤ m.z T := by
  rw [← m.z0]
  apply AC.compare m.az le_rfl hT le_rfl
  filter_upwards [m.step, ae_restrict_mem measurableSet_Icc] with t h ht
  rw [h.2.2.2.2.deriv, hx t ht, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
  have hθ : 0 ≤ θ (m.u t) := by unfold θ; linarith [(abs_le.mp h.1).1]
  positivity

end Motion
end ScalarSTLC
