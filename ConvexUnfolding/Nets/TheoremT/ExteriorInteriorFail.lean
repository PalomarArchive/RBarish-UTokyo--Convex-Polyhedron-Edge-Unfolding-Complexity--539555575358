module

public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Twelve strict failures from a common interior point
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorOverlap

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI.Fib.FwdK

theorem between_edge_fails (t : Triangle Rat) (u v w p : Point Rat) (hp : Interior t p)
    (hlo : 0<orient u v p) (hhi : orient u v p<orient u v w) : EdgeFails t u v w := by
  constructor
  · apply Classical.byContradiction
    intro hn
    have ha : ExteriorCorners u v t := by
      have h (c : Point Rat) (hc : c∈corners3 t) : ¬0<orient u v c :=
        fun h => hn ⟨c,hc,h⟩
      exact ⟨by have := h t.a (by simp [corners3]); grind,
        by have := h t.b (by simp [corners3]); grind,
        by have := h t.c (by simp [corners3]); grind⟩
    have := closed_in_exterior _ _ _ _ ha (interior_closed _ _ hp)
    grind
  · apply Classical.byContradiction
    intro hn
    have h (c : Point Rat) (hc : c∈corners3 t) : orient u v w≤orient u v c :=
      by have h : ¬orient u v c<orient u v w := fun h => hn ⟨c,hc,h⟩; grind
    have ha := h t.a (by simp [corners3])
    have hb := h t.b (by simp [corners3])
    have hc := h t.c (by simp [corners3])
    obtain ⟨a,b,c,ha',hb',hc',hs,rfl⟩ := hp
    rw [orient_combination u v t a b c hs] at hhi
    have h1 := Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt ha')
    have h2 := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hb')
    have h3 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt hc')
    have he : a*orient u v w+b*orient u v w+c*orient u v w=orient u v w := by
      rw [←Rat.add_mul,←Rat.add_mul,hs,Rat.one_mul]
    grind

theorem interior_fails_left (s t : Triangle Rat) (hs : Counterclockwise s)
    (p : Point Rat) (hp : Interior s p) (ht : Interior t p) :
    EdgeFails t s.a s.b s.c ∧ EdgeFails t s.b s.c s.a ∧ EdgeFails t s.c s.a s.b := by
  obtain ⟨ha,hb,hc⟩ := (interior_iff_strictEdges s p hs).mp hp
  have h := orientation_sum s p
  have hbc : orient s.b s.c s.a=orient s.a s.b s.c := by unfold orient; grind
  have hca : orient s.c s.a s.b=orient s.a s.b s.c := by unfold orient; grind
  exact ⟨between_edge_fails t _ _ _ p ht ha (by grind),
    between_edge_fails t _ _ _ p ht hb (by grind),between_edge_fails t _ _ _ p ht hc (by grind)⟩

theorem interior_allFail (s t : Triangle Rat) (hs : Counterclockwise s)
    (ht : Counterclockwise t) (p : Point Rat) (hp : Interior s p) (hq : Interior t p) :
    AllFail s t := by
  obtain ⟨a,b,c⟩ := interior_fails_left s t hs p hp hq
  exact ⟨a,b,c,interior_fails_left t s ht p hq hp⟩

#print axioms interior_allFail
end ConvexUnfolding.SectionK.ExteriorOverlap
