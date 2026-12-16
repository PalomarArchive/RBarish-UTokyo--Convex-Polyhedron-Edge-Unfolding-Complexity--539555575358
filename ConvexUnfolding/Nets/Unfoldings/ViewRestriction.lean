module

public import ConvexUnfolding.Nets.Strong.Class1

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Weak geometric acceptance restricts to a matched assembly view

The geometric part of class-1 forward acceptance is inherited by restriction
to a duplicate-free face list. View validity and route validity remain explicit
combinatorial inputs to the final checker statement. No reference-row or
nonoverlap premise is added beyond the supplied accepted full development.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract
open ConvexUnfolding.SectionI.Strong.Restrict

theorem geometric_view (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hnd : A.Nodup) (hA : ∀ a, a ∈ A → a < m.faces.length)
    (hvm : ViewMatches m M A R) (hgeo : Geometric (K := Rat) m M) :
    Geometric (K := Rat) (viewMeshA m A R).1 (viewMeshA m A R).2 := by
  obtain ⟨q, hg, hd, hpd⟩ := hgeo
  exact ⟨fun i => q (A.getD i 0),
    ConvexUnfolding.SectionI.Strong.Class1.restrict_dev m M A R hnd hA hvm q hg hd hpd⟩

/-- Only the view's combinatorial validity remains after full-mask acceptance. -/
theorem view_check_of_check (m : Mesh) (M : List Bool) (A : List Nat) (R : List (Nat × Nat))
    (hc : check m M = true) (hnd : A.Nodup) (hA : ∀ a, a ∈ A → a < m.faces.length)
    (hvm : ViewMatches m M A R) (hmv : MeshValid (viewMeshA m A R).1)
    (hrv : RouteValid (viewMeshA m A R).1 (viewMeshA m A R).2
      (traversal (viewMeshA m A R).1 (viewMeshA m A R).2)) :
    check (viewMeshA m A R).1 (viewMeshA m A R).2 = true := by
  have hgeo := ((check_correct (K := Rat) m M).mp hc).2.2
  exact (check_correct (K := Rat) _ _).mpr
    ⟨hmv, hrv, geometric_view m M A R hnd hA hvm hgeo⟩

end ConvexUnfolding.SectionJ.Development

#print axioms ConvexUnfolding.SectionJ.Development.geometric_view
#print axioms ConvexUnfolding.SectionJ.Development.view_check_of_check
