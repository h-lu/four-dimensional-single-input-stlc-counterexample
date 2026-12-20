module

public import ScalarSTLC.Scaled
public import ScalarSTLC.Tangency
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! An outward curve can be followed arbitrarily closely in x,c,y,P,time
by finite endpoint-valued words. The time variable of the comparison curve
is a parameter, so no inverse change of time is needed. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Scaled

/-- The last two numbers are cost and elapsed time, not controlled states. -/
abbrev Record := ℝ × ℝ × ℝ × ℝ × ℝ

def words : Set Record :=
  {v | Witness v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2}

/-- Add a +1 leg of length r, then a -1 leg of length s. -/
def step (r s : ℝ) (v : Record) : Record :=
  let x := v.1
  let c := v.2.1
  let y := v.2.2.1
  (x+r-s, c+(x+r)^2-(x+r-s)^2, y+c*((x+r)^2-x^2)/2,
    v.2.2.2.1 + Leg.ΔP x c y (x+r), v.2.2.2.2+r+s)

lemma step_closed {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    MapsTo (step r s) (closure words) (closure words) := by
  have hc : Continuous (step r s) := by
    unfold step Leg.ΔP Leg.P
    fun_prop
  intro v hv
  apply map_mem_closure hc hv
  rintro ⟨x,c,y,p,t⟩ (h : Witness x c y p t)
  have h' := (h.up (le_add_of_nonneg_right hr)).down (sub_le_self _ hs)
  simp only [add_sub_cancel_left, sub_sub_cancel] at h'
  exact h'

def rate (a b : ℝ) (v : Record) : Record :=
  let x := v.1
  let c := v.2.1
  let y := v.2.2.1
  (a-b, 2*b*x, a*x*c, a*q x c y^2, a+b)

@[simp] lemma step_zero (v : Record) : step 0 0 v = v := by
  rcases v with ⟨x,c,y,p,t⟩
  simp [step,Leg.ΔP,sub_self]

lemma step_deriv (a b t : ℝ) (v : Record) :
    HasDerivAt (fun r => step (a*(r-t)) (b*(r-t)) v) (rate a b v) t := by
  rcases v with ⟨x,c,y,p,d⟩
  have ha := ((hasDerivAt_id' t).sub_const t).const_mul a
  have hb := ((hasDerivAt_id' t).sub_const t).const_mul b
  have hw := ha.const_add x
  have hx := hw.fun_sub hb
  have hc := ((hw.pow 2).const_add c).fun_sub (hx.pow 2)
  have hy := ((((hw.pow 2).sub_const (x^2)).const_mul c).div_const 2).const_add y
  let m := y-c*x^2/2
  have hp := (((Leg.P_deriv c m (x+a*(t-t))).comp t hw).sub_const (Leg.P c m x)).const_add p
  have hd := (ha.const_add d).fun_add hb
  apply (hx.prodMk (hc.prodMk (hy.prodMk (hp.prodMk hd)))).congr_deriv
  simp [rate, m, sub_self]
  ring_nf
  simp

theorem approximate {L : ℝ} (hL : 0 ≤ L) {A B : ℝ → ℝ}
    (ha : ContDiff ℝ 1 A) (hb : ContDiff ℝ 1 B)
    (hn : ∀ t ∈ Ico 0 L, 0 ≤ A t ∧ 0 ≤ B t)
    {f : ℝ → Record} (h0 : f 0 ∈ words)
    (hf : ∀ t, HasDerivAt f (rate (A t) (B t) (f t)) t) :
    f L ∈ closure words := by
  let v : ℝ × Record → Record := fun z => rate (A z.1) (B z.1) z.2
  have hv : ContDiff ℝ 1 v := by
    unfold v rate q
    fun_prop
  apply follows_closure hL f v h0 hv hf
  intro t ht y hy
  refine ⟨fun r => step (A t*(r-t)) (B t*(r-t)) y, by simp [sub_self],
    step_deriv _ _ _ _, ?_⟩
  intro r hr
  exact step_closed (mul_nonneg (hn t ht).1 (sub_nonneg.mpr hr))
    (mul_nonneg (hn t ht).2 (sub_nonneg.mpr hr)) hy

end Scaled
end ScalarSTLC
