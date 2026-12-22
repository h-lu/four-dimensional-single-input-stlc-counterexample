module

public import ScalarSTLC.Operations

/-! §2, motion of the first three coordinates. We keep the time and the
actual height of the word as continuous functions of the target. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Steering
open Leg

def C (x r : ℝ) := r - x^2/2
def Yc (x r s : ℝ) := (r^2-C x r^2/2-s)/2
def moments (x r s z : ℝ) := vec x (C x r) (Yc x r s) z

/-- x grows at unit rate, so the two moments change by the differences of
the second and fourth powers divided by their respective degrees. -/
lemma up {x w : ℝ} (h : x ≤ w) (r s z : ℝ) :
    Run (w-x) (moments x r s z)
      (moments w (r+(w^2-x^2)/2) (s+(w^4-x^4)/4)
        (z+gainUp x (C x r) (Yc x r s) w)) := by
  apply (Run.rise_to h (C x r) (Yc x r s) z).cast rfl rfl
  unfold moments Yc C
  ring_nf

lemma down {x w : ℝ} (h : w ≤ x) (r s z : ℝ) :
    Run (x-w) (moments x r s z)
      (moments w (r+(x^2-w^2)/2) (s+(x^4-w^4)/4)
        (z+gainDown x (Yc x r s) w)) := by
  apply (Run.fall_to h (C x r) (Yc x r s) z).cast rfl rfl
  unfold moments Yc C
  ring_nf

/-- Continuous target dependence, vanishing at the origin. -/
structure Small (f : E → ℝ) : Prop where
  cont : Continuous f
  zero : f 0 = 0

/-- A whole family of words from the origin. Both the elapsed time and the
uncompensated height go to zero with the target. -/
structure Plan (x r s : E → ℝ) : Prop where
  sx : Small x
  sr : Small r
  ss : Small s
  paths : ∃ d H : E → ℝ, Small d ∧ Small H ∧
    ∀ p, Run (d p) 0 (moments (x p) (r p) (s p) (H p))

namespace Plan

variable {x r s w : E → ℝ}

lemma congr {x' r' s' : E → ℝ} (h : Plan x r s)
    (hx : ∀ p, x p = x' p) (hr : ∀ p, r p = r' p) (hs : ∀ p, s p = s' p) :
    Plan x' r' s' := by rwa [← funext hx, ← funext hr, ← funext hs]

lemma origin : Plan 0 0 0 := by
  have h : Small 0 := ⟨continuous_const,rfl⟩
  exact ⟨h,h,h,0,0,h,h,fun p => by simpa [moments,C,Yc] using Run.nil 0⟩

lemma goUp (h : Plan x r s) (hw : Small w) (hxw : ∀ p, x p ≤ w p) :
    Plan w (fun p => r p+(w p^2-x p^2)/2) (fun p => s p+(w p^4-x p^4)/4) := by
  obtain ⟨d,H,hd,hh,hp⟩ := h.paths
  have cx := h.sx.cont
  have cr := h.sr.cont
  have cs := h.ss.cont
  have cw := hw.cont
  have cd := hd.cont
  have ch := hh.cont
  refine ⟨hw,⟨by fun_prop,?_⟩,⟨by fun_prop,?_⟩,
    fun p => d p+(w p-x p), fun p => H p+gainUp (x p) (C (x p) (r p)) (Yc (x p) (r p) (s p)) (w p),
    ⟨by fun_prop,?_⟩,⟨?_,?_⟩,fun p => (hp p).trans (up (hxw p) _ _ _)⟩
  · simp [h.sr.zero,h.sx.zero,hw.zero]
  · simp [h.ss.zero,h.sx.zero,hw.zero]
  · simp [hd.zero,h.sx.zero,hw.zero]
  · unfold gainUp ΔP ΔJ P J Yc C
    fun_prop
  · simp [gainUp,ΔP,ΔJ,h.sx.zero,hw.zero,hh.zero,sub_self]

lemma goDown (h : Plan x r s) (hw : Small w) (hxw : ∀ p, w p ≤ x p) :
    Plan w (fun p => r p+(x p^2-w p^2)/2) (fun p => s p+(x p^4-w p^4)/4) := by
  obtain ⟨d,H,hd,hh,hp⟩ := h.paths
  have cx := h.sx.cont
  have cr := h.sr.cont
  have cs := h.ss.cont
  have cw := hw.cont
  have cd := hd.cont
  have ch := hh.cont
  refine ⟨hw,⟨by fun_prop,?_⟩,⟨by fun_prop,?_⟩,
    fun p => d p+(x p-w p), fun p => H p+gainDown (x p) (Yc (x p) (r p) (s p)) (w p),
    ⟨by fun_prop,?_⟩,⟨?_,?_⟩,fun p => (hp p).trans (down (hxw p) _ _ _)⟩
  · simp [h.sr.zero,h.sx.zero,hw.zero]
  · simp [h.ss.zero,h.sx.zero,hw.zero]
  · simp [hd.zero,h.sx.zero,hw.zero]
  · unfold gainDown Yc C
    fun_prop
  · simp [gainDown,h.sx.zero,hw.zero,hh.zero]

lemma positive (h : Plan 0 r s) (hw : Small w) (hw₀ : ∀ p, 0 ≤ w p) :
    Plan 0 (fun p => r p+w p^2) (fun p => s p+w p^4/2) := by
  have g := (h.goUp hw hw₀).goDown origin.sx hw₀
  apply g.congr (fun _ => rfl) <;> intro p <;> simp <;> ring

lemma negative (h : Plan 0 r s) (hw : Small w) (hw₀ : ∀ p, 0 ≤ w p) :
    Plan 0 (fun p => r p-w p^2) (fun p => s p-w p^4/2) := by
  have hv : Small (fun p => -w p) := ⟨hw.cont.neg, by simp [hw.zero]⟩
  have hv₀ (p : E) : -w p ≤ 0 := neg_nonpos.mpr (hw₀ p)
  have g := (h.goDown hv hv₀).goUp origin.sx hv₀
  apply g.congr (fun _ => rfl) <;> intro p <;> simp <;> ring

end Plan
end Steering
end ScalarSTLC
