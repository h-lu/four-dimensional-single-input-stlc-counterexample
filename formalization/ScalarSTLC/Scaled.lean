module

public import ScalarSTLC.Operations

/-! Track elapsed time and the two costs of a finite word. The parameter b
dilates all its durations. The actual state always belongs to ℝ⁴. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Scaled
open Leg

def state (b x c y P J : ℝ) : E :=
  vec (b*x) (b^2*c) (b^4*y) (b^9 * P - b^11 * J)

/-- P and J are the two unscaled costs. Their degrees differ by two. -/
def Witness (x c y P t : ℝ) : Prop :=
  ∃ J : ℝ, 0 ≤ J ∧ ∀ b : ℝ, 0 ≤ b → Run (b*t) 0 (state b x c y P J)

lemma zero : Witness 0 0 0 0 0 := by
  refine ⟨0,le_rfl,fun b _ => ?_⟩
  simpa [state] using Run.nil 0

lemma up_gain (b x c y w : ℝ) :
    gainUp (b*x) (b^2*c) (b^4*y) (b*w) =
      b^9 * ΔP x c y w - b^11 * ΔJ x c y w := by
  have h : b^4*y-b^2*c*(b*x)^2/2 = b^4*(y-c*x^2/2) := by ring
  unfold gainUp ΔP ΔJ
  rw [h]
  generalize y-c*x^2/2 = r
  unfold P J
  ring

lemma up_run {b t x w c y p j : ℝ} (h : Run (b*t) 0 (state b x c y p j))
    (hb : 0 ≤ b) (hw : x ≤ w) :
    Run (b*(t+(w-x))) 0
      (state b w c (y+c*(w^2-x^2)/2) (p+ΔP x c y w) (j+ΔJ x c y w)) := by
  have g := Run.rise_to (mul_le_mul_of_nonneg_left hw hb) (b^2*c) (b^4*y)
    (b^9*p-b^11*j)
  apply (h.trans g).cast (by ring) rfl
  rw [up_gain]
  unfold state
  ring_nf

lemma down_run {b t x w c y p j : ℝ} (h : Run (b*t) 0 (state b x c y p j))
    (hb : 0 ≤ b) (hw : w ≤ x) :
    Run (b*(t+(x-w))) 0
      (state b w (c+x^2-w^2) y p (j+y^2*(x^3-w^3)/3)) := by
  have g := Run.fall_to (mul_le_mul_of_nonneg_left hw hb) (b^2*c) (b^4*y)
    (b^9*p-b^11*j)
  apply (h.trans g).cast (by ring) rfl
  unfold state gainDown
  ring_nf

namespace Witness
variable {t x w c y p : ℝ}

lemma up (h : Witness x c y p t) (hw : x ≤ w) :
    Witness w c (y+c*(w^2-x^2)/2) (p+ΔP x c y w) (t+(w-x)) := by
  obtain ⟨j,hj,hr⟩ := h
  exact ⟨_,add_nonneg hj (ΔJ_nonneg hw c y), fun b hb => up_run (hr b hb) hb hw⟩

lemma down (h : Witness x c y p t) (hw : w ≤ x) :
    Witness w (c+x^2-w^2) y p (t+(x-w)) := by
  obtain ⟨j,hj,hr⟩ := h
  have h₃ : w^3 ≤ x^3 := (show Odd (3:ℕ) from ⟨1,rfl⟩).strictMono_pow.monotone hw
  have hn : 0 ≤ y^2*(x^3-w^3)/3 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₃)) (by norm_num)
  exact ⟨_,add_nonneg hj hn,fun b hb => down_run (hr b hb) hb hw⟩

/-- Exact return to x=0 and reflection. The J from the outbound part is kept. -/
lemma close (h : Witness x c y p t) (hx : 0 ≤ x) :
    ∃ j : ℝ, y^2*x^3/3 ≤ j ∧ ∀ b : ℝ, 0 ≤ b →
      Run (2*(b*(t+x))) 0 (vec 0 0 0 (2*(b^9*p-b^11*j))) := by
  obtain ⟨j,hj,hr⟩ := h
  refine ⟨j + y^2*x^3/3, le_add_of_nonneg_left hj, ?_⟩
  intro b hb
  have g := down_run (hr b hb) hb hx
  simp only [state, mul_zero, sub_zero, zero_pow (show 3 ≠ 0 by decide)] at g
  exact g.double

end Witness

def P₀ : ℝ := 564160/3

lemma start : Witness 1 (-16) 120 P₀ 9 := by
  have h := (zero.down (show (-4:ℝ) ≤ 0 by norm_num)).up (show (-4:ℝ) ≤ 1 by norm_num)
  norm_num [ΔP,P,P₀] at h ⊢
  exact h

end Scaled
end ScalarSTLC
