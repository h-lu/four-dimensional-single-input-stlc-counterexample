module

public import ScalarSTLC.Profile

/-! Elementary bounds on the outward arc. Coarse constants suffice for the
qualitative existence of a negative loop and leave strict time slack. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Profile
open Scaled Real
variable {s : ℝ}

lemma B_bound (hs : 0 ≤ s) : B s ≤ 34*Xs s := by
  have h : 1 ≤ exp s := one_le_exp_iff.mpr hs
  have h₉ : exp s ≤ exp s^9 := le_self_pow₀ h (by norm_num)
  unfold B Xs
  rw [div_le_iff₀ (by positivity)]
  linarith only [add_one_le_exp s,hs,h₉]

lemma C_bound (hs : 0 ≤ s) : C s ^ 2 / 4 ≤ 64 / exp s := by
  have h : 1 ≤ exp s := one_le_exp_iff.mpr hs
  have h₁ : (16+12*s)^2 ≤ (16*exp s)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp s]) 2
  have h₂ : exp s ^ 2 ≤ exp s ^ 9 := pow_le_pow_right₀ h (by norm_num)
  have h₃ : (16+12*s)^2 ≤ 256*exp s^9 := by linarith
  unfold C
  field_simp
  linarith only [h₃]

lemma cost_bound (hs : 0 ≤ s) : cost s ≤ 278784 := by
  have hA : A s ≤ 36*Xs s := by unfold A; linarith [B_bound hs]
  have hq : q (Xs s) (C s) (Ys s) ≤ 88 / exp s := by
    rw [cancel]
    have he : 88 / exp s = 24 / exp s + 64 / exp s := by ring
    rw [he]
    exact add_le_add le_rfl (C_bound hs)
  have hn : 0 ≤ q (Xs s) (C s) (Ys s) := by rw [cancel]; positivity
  unfold cost
  calc
    _ ≤ 36*Xs s * (88 / exp s)^2 :=
      mul_le_mul hA (pow_le_pow_left₀ hn hq 2) (sq_nonneg _) (by unfold Xs; positivity)
    _ = 278784 := by unfold Xs; field_simp; norm_num

lemma total_bound (hs : 1 ≤ s) : total s ≤ 500000*s := by
  have hs₀ : 0 ≤ s := by linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) hs₀
    (cost_cont.intervalIntegrable _ _) (g := fun _ => 278784) intervalIntegrable_const
    (fun _ ht => cost_bound ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold total P₀
  linarith

lemma time_bound (hs : 0 ≤ s) : time s ≤ 35*Xs s := by
  have hc : Continuous (fun r => 70*Xs r) := by unfold Xs; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hs
    (clock_cont.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (by
      intro r hr
      unfold clockRate A
      linarith [B_bound hr.1])
  have hd (r : ℝ) : HasDerivAt (fun u => 35*Xs u) (70*Xs r) r :=
    ((X_deriv r).const_mul 35).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        (hc.intervalIntegrable _ _)] at h
  have he : Xs 0 = 1 := by simp [Xs]
  rw [he] at h
  unfold time
  linarith

lemma return_bound (hs : 0 ≤ s) :
    192 * Xs s ^ 2 * s^2 ≤ Ys s ^ 2 * Xs s ^ 3 / 3 := by
  have hy : 24*s / exp s ≤ Ys s := by
    unfold Ys Φ
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) (exp_pos _).le
  calc
    _ = (24*s / exp s)^2 * Xs s ^ 3 / 3 := by unfold Xs; field_simp; ring
    _ ≤ _ := by
      have h := posX s
      gcongr

/-- Sufficient open inequalities, evaluated at a *single* finite word. -/
def good (T b : ℝ) (v : Record) : Prop :=
  0 < v.1 ∧ 2*(b*(v.2.2.2.2+v.1)) < T/2 ∧
    v.2.2.2.1 < b^2*(v.2.2.1^2*v.1^3/3)

lemma good_open (T b : ℝ) : IsOpen {v : Record | good T b v} := by
  unfold good
  have h₁ : IsOpen {v : Record | 2*(b*(v.2.2.2.2+v.1)) < T/2} := by
    apply isOpen_lt <;> fun_prop
  have h₂ : IsOpen {v : Record | v.2.2.2.1 < b^2*(v.2.2.1^2*v.1^3/3)} := by
    apply isOpen_lt <;> fun_prop
  have h₀ : IsOpen {v : Record | 0 < v.1} := isOpen_lt continuous_const continuous_fst
  exact h₀.inter (h₁.inter h₂)

lemma curve_good {T a b L : ℝ} (hT : 0 < T) (ha : a = T/200)
    (hL : L = 1 + 10000/a^2) (hb : b = a / Xs L) : good T b (curve L) := by
  have ha₀ : 0 < a := by rw [ha]; positivity
  have hL₁ : 1 ≤ L := by rw [hL]; exact le_add_of_nonneg_right (by positivity)
  have hL₀ : 0 < L := by linarith
  have hx := posX L
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hbx : b * Xs L = a := by rw [hb, div_mul_cancel₀ _ hx.ne']
  have hscale : a^2 * L = a^2 + 10000 := by rw [hL]; field_simp
  refine ⟨hx,?_,?_⟩
  · change 2*(b*(time L + Xs L)) < T/2
    linarith [mul_le_mul_of_nonneg_left (time_bound hL₀.le) hb₀.le]
  · change total L < b^2 * (Ys L^2 * Xs L^3 / 3)
    calc
      _ ≤ 500000*L := total_bound hL₁
      _ < 192*(a^2+10000)*L := by nlinarith [mul_nonneg (sq_nonneg a) hL₀.le]
      _ = b^2 * (192*Xs L^2 * L^2) := by rw [← hscale, ← hbx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (return_bound hL₀.le) (sq_nonneg _)

theorem finite_good {T : ℝ} (hT : 0 < T) :
    ∃ (b : ℝ) (v : Record), 0 < b ∧ v ∈ words ∧ good T b v := by
  let a := T/200
  let L := 1 + 10000/a^2
  let b := a / Xs L
  have ha : 0 < a := by unfold a; positivity
  have hL : 0 < L := by unfold L; positivity
  have hb : 0 < b := div_pos ha (posX L)
  have hg : good T b (curve L) := curve_good hT (a := a) rfl rfl rfl
  obtain ⟨v,hv,hw⟩ := mem_closure_iff_nhds.mp (curve_closure hL.le)
    _ ((good_open T b).mem_nhds hg)
  exact ⟨b,v,hb,hw,hv⟩

end Profile
end ScalarSTLC
