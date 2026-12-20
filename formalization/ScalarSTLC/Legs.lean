module

public import ScalarSTLC.Bang
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact polynomial flows for the two allowed endpoint values.
On a +1 leg, c and b = y - c x²/2 are constant. On a -1 leg,
a = c + x² and y are constant. No numerical ODE integration occurs. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Leg

def P (c b x : ℝ) := b^2*x + (5*b*c/3)*x^3 + (5*c^2/4)*x^5
def J (c b x : ℝ) := (b^2/3)*x^3 + (b*c/5)*x^5 + (c^2/28)*x^7
def rise (c b z x : ℝ) : E := vec x c (b+c*x^2/2) (z+P c b x-J c b x)
def fall (a y z x : ℝ) : E := vec x (a-x^2) y (z+y^2*x^3/3)

lemma P_deriv (c b x : ℝ) :
    HasDerivAt (P c b) (q x c (b+c*x^2/2)^2) x := by
  have h := (((hasDerivAt_id' x).const_mul (b^2)).fun_add
    ((hasDerivAt_pow 3 x).const_mul (5*b*c/3))).fun_add
      ((hasDerivAt_pow 5 x).const_mul (5*c^2/4))
  exact h.congr_deriv (by norm_num [q]; ring)

lemma J_deriv (c b x : ℝ) :
    HasDerivAt (J c b) (x^2*(b+c*x^2/2)^2) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul (b^2/3)).fun_add
    ((hasDerivAt_pow 5 x).const_mul (b*c/5))).fun_add
      ((hasDerivAt_pow 7 x).const_mul (c^2/28))
  exact h.congr_deriv (by norm_num; ring)

lemma J_mono (c b : ℝ) : Monotone (J c b) :=
  monotone_of_hasDerivAt_nonneg (J_deriv c b) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rise_deriv (c b z x : ℝ) :
    HasDerivAt (rise c b z) (rhs X (rise c b z x) 1) x := by
  have hy := (((hasDerivAt_pow 2 x).const_mul c).div_const 2).const_add b
  have hz := ((P_deriv c b x).const_add z).fun_sub (J_deriv c b x)
  apply (vec_deriv (hasDerivAt_id' x) (hasDerivAt_const x c) hy hz).congr_deriv
  rw [equations]
  norm_num [rise, θ]
  ring_nf

lemma fall_deriv (a y z x t : ℝ) :
    HasDerivAt (fun s => fall a y z (x-s)) (rhs X (fall a y z (x-t)) (-1)) t := by
  have hx := (hasDerivAt_id' t).const_sub x
  have hc := (hx.pow 2).const_sub a
  have hz := (((hx.pow 3).const_mul (y^2)).div_const 3).const_add z
  apply (vec_deriv hx hc (hasDerivAt_const t y) hz).congr_deriv
  rw [equations]
  norm_num [fall, θ]
  ring_nf

lemma vec_smooth {x c y z : ℝ → ℝ} (hx : ContDiff ℝ 1 x)
    (hc : ContDiff ℝ 1 c) (hy : ContDiff ℝ 1 y) (hz : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 (fun t => vec (x t) (c t) (y t) (z t)) := by
  have he (t : ℝ) : x t • coordVec 0 + c t • coordVec 1 +
      y t • coordVec 2 + z t • coordVec 3 = vec (x t) (c t) (y t) (z t) :=
    expand (vec (x t) (c t) (y t) (z t))
  simp_rw [← he]
  fun_prop

lemma up_realizes {x w : ℝ} (h : x ≤ w) (c b z : ℝ) :
    Realizes (w-x) (rise c b z x) (rise c b z w) := by
  let γ := fun t : ℝ => rise c b z (x+t)
  have hc : ContDiff ℝ 1 γ := by
    unfold γ rise P J
    apply vec_smooth <;> fun_prop
  have hd (t : ℝ) : HasDerivAt γ (rhs X (γ t) 1) t := by
    have h' := (rise_deriv c b z (x+t)).scomp t ((hasDerivAt_id' t).const_add x)
    rw [one_smul] at h'
    exact h'
  simpa [γ] using Realizes.piece (Bang.plus (sub_nonneg.mpr h)) hc hd

lemma down_realizes {x w : ℝ} (h : w ≤ x) (a y z : ℝ) :
    Realizes (x-w) (fall a y z x) (fall a y z w) := by
  have hc : ContDiff ℝ 1 (fun s => fall a y z (x-s)) := by
    unfold fall
    apply vec_smooth <;> fun_prop
  simpa using Realizes.piece (Bang.minus (sub_nonneg.mpr h)) hc (fall_deriv a y z x)

end Leg

open Leg

/-- Finite derivations only. Each generating arc solves the given vector
equation, and every derivation will give a control term of type `Bang`. -/
inductive Run : ℝ → E → E → Prop
  | up {x w : ℝ} (c b z : ℝ) (h : x ≤ w) :
      Run (w-x) (rise c b z x) (rise c b z w)
  | down {x w : ℝ} (a y z : ℝ) (h : w ≤ x) :
      Run (x-w) (fall a y z x) (fall a y z w)
  | trans {d e : ℝ} {p w r : E} :
      Run d p w → Run e w r → Run (d+e) p r

namespace Run

variable {d : ℝ} {p w : E}

theorem realizes (h : Run d p w) : Realizes d p w := by
  induction h with
  | up c b z h => exact up_realizes h c b z
  | down a y z h => exact down_realizes h a y z
  | trans _ _ h g => exact h.trans g

theorem duration (h : Run d p w) : 0 ≤ d := by
  induction h with
  | up _ _ _ h | down _ _ _ h => exact sub_nonneg.mpr h
  | trans _ _ h g => exact add_nonneg h g

lemma cast {d' : ℝ} {p' w' : E} (h : Run d p w) (hd : d = d') (hp : p = p') (hw : w = w') :
    Run d' p' w' := hd ▸ hp ▸ hw ▸ h

end Run
end ScalarSTLC
