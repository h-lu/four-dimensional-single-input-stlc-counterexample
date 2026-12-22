module

public import ScalarSTLC.Legs

/-! Flow composition, vertical translation, reflection, and exact padding. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Leg

def ΔP (x c y w : ℝ) := P c (y-c*x^2/2) w - P c (y-c*x^2/2) x
def ΔJ (x c y w : ℝ) := J c (y-c*x^2/2) w - J c (y-c*x^2/2) x
def gainUp (x c y w : ℝ) := ΔP x c y w - ΔJ x c y w
def gainDown (x y w : ℝ) := y^2*(w^3-x^3)/3

lemma ΔJ_nonneg {x w : ℝ} (h : x ≤ w) (c y : ℝ) : 0 ≤ ΔJ x c y w :=
  sub_nonneg.mpr (J_mono _ _ h)

def reflect (p : E) := vec (-p 0) (p 1) (p 2) (-p 3)
def offset (h : ℝ) (p : E) := vec (p 0) (p 1) (p 2) (p 3 + h)

@[simp] lemma reflect_rise (c b z x : ℝ) :
    reflect (rise c b z x) = rise c b (-z) (-x) := by
  simp [reflect, rise, P, J]
  ring_nf

@[simp] lemma reflect_fall (a y z x : ℝ) :
    reflect (fall a y z x) = fall a y (-z) (-x) := by
  simp [reflect, fall]
  ring_nf

@[simp] lemma offset_rise (c b z x h : ℝ) :
    offset h (rise c b z x) = rise c b (z+h) x := by
  simp [offset, rise]
  ring_nf

@[simp] lemma offset_fall (a y z x h : ℝ) :
    offset h (fall a y z x) = fall a y (z+h) x := by
  simp [offset, fall]
  ring_nf

end Leg

open Leg
namespace Run

variable {p r : E} {d x w : ℝ}

lemma rise_to (h : x ≤ w) (c y z : ℝ) :
    Run (w-x) (vec x c y z) (vec w c (y+c*(w^2-x^2)/2) (z+gainUp x c y w)) := by
  let b := y-c*x^2/2
  apply (up c b (z-P c b x+J c b x) h).cast rfl
  · unfold rise b
    ring_nf
  · unfold rise b gainUp ΔP ΔJ
    ring_nf

lemma fall_to (h : w ≤ x) (c y z : ℝ) :
    Run (x-w) (vec x c y z) (vec w (c+x^2-w^2) y (z+gainDown x y w)) := by
  apply (down (c+x^2) y (z-y^2*x^3/3) h).cast rfl
  · unfold fall
    ring_nf
  · unfold fall gainDown
    ring_nf

lemma nil (p : E) : Run 0 p p := by
  have h := rise_to (le_refl (p 0)) (p 1) (p 2) (p 3)
  simpa [gainUp,ΔP,ΔJ] using h

lemma reverse (h : Run d p r) : Run d (reflect r) (reflect p) := by
  induction h with
  | up c b z h => simpa [sub_eq_add_neg,add_comm] using up c b (-z) (neg_le_neg h)
  | down a y z h => simpa [sub_eq_add_neg,add_comm] using down a y (-z) (neg_le_neg h)
  | trans _ _ h g => rw [add_comm]; exact g.trans h

lemma translate (h : Run d p r) (v : ℝ) : Run d (offset v p) (offset v r) := by
  induction h with
  | up c b z h => simpa using up c b (z+v) h
  | down a y z h => simpa using down a y (z+v) h
  | trans _ _ h g => exact h.trans g

lemma double {c y z : ℝ} (h : Run d 0 (vec 0 c y z)) :
    Run (2*d) 0 (vec 0 0 0 (2*z)) := by
  have g := h.reverse.translate (2*z)
  have gr : Run d (vec 0 c y z) (vec 0 0 0 (2*z)) := by
    simpa [offset, reflect, show -z+2*z=z by ring] using g
  rw [two_mul]
  exact h.trans gr

lemma pad {T : ℝ} (hT : 0 ≤ T) : Run T 0 0 := by
  let l := T/4
  have hl : 0 ≤ l := by unfold l; positivity
  have a : Run l 0 (vec l 0 0 0) := by
    simpa [rise,P,J] using up 0 0 0 hl
  have b : Run (2*l) (vec l 0 0 0) (vec (-l) 0 0 0) := by
    have hl' : -l ≤ l := by linarith
    apply (down (l^2) 0 0 hl').cast (by ring)
    · unfold fall; ring_nf
    · unfold fall; ring_nf
  have c : Run l (vec (-l) 0 0 0) 0 := by
    simpa [rise,P,J] using up 0 0 0 (show -l ≤ 0 by linarith)
  exact ((a.trans b).trans c).cast (by unfold l; ring) rfl rfl

lemma fill {T : ℝ} (h : Run d 0 p) (hd : d ≤ T) : Run T 0 p :=
  ((pad (sub_nonneg.mpr hd)).trans h).cast (sub_add_cancel ..) rfl rfl

end Run
end ScalarSTLC
