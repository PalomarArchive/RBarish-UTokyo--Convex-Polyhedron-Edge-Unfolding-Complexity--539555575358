module

public import ConvexUnfolding.Nets.Obstruction.StrictRows
public import ConvexUnfolding.Nets.Fibers.FwdB2
public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict row separation in the original checker record order

The forward reference witness asserts equality of open interiors after per-face
orientation changes. A rational affine half-plane containing that open interior
contains the whole closed face. This transfers the strict row conclusion
without assuming an additional boundary correspondence in the witness.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.StrictRows

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib

private theorem closed_side_of_interior_side (s : Triangle Rat) (a b : Point Rat)
    (h : ∀ q, Interior s q → 0 ≤ orient a b q) (p : Point Rat)
    (hp : Closed s p) : 0 ≤ orient a b p := by
  have rev (q : Point Rat) : orient b a q = -orient a b q := by unfold orient; grind
  by_cases hex : ExteriorCorners b a s
  · have hv := closed_in_exterior b a s p hex hp
    rw [rev] at hv
    grind
  · obtain ⟨q, hq, hv⟩ := FwdT.interior_inside s b a hex
    have hside := h q hq
    rw [rev] at hv
    grind

/-- Interior containment in a counterclockwise face implies containment
of the closed rational triangles under the same point correspondence. -/
theorem closed_of_interior_inclusion (s t : Triangle Rat) (ht : Counterclockwise t)
    (h : ∀ q, Interior s q → Interior t q) (p : Point Rat) (hp : Closed s p) : Closed t p := by
  apply (closed_iff_weakEdges t p ht).mpr
  have hq (q : Point Rat) (hs : Interior s q) := (interior_iff_strictEdges t q ht).mp (h q hs)
  exact ⟨closed_side_of_interior_side s t.a t.b (fun q hs => Rat.le_of_lt (hq q hs).1) p hp,
    closed_side_of_interior_side s t.b t.c (fun q hs => Rat.le_of_lt (hq q hs).2.1) p hp,
    closed_side_of_interior_side s t.c t.a (fun q hs => Rat.le_of_lt (hq q hs).2.2) p hp⟩

/-- All pairs with either directed U(b) certificate are strictly separated
in one actual unfolding of the checker records for the supplied reference. -/
theorem record_rows_closed (m : Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (C Γ ds dr : Rat)
    (hD : FwdB2.TData2 m mask X Lay V (AdmW 4) C Γ) (hC : C < ds) (hΓ : Γ < dr) :
    ∃ X0 : Nat → Triangle Rat, Unfolding (CT.trIn m mask) X0 ∧
      ∀ i j, i<CT.trF m mask → j<CT.trF m mask →
        (FwdB.CertAny Lay V (AdmW 4) i j ds dr ∨ FwdB.CertAny Lay V (AdmW 4) j i ds dr) →
          ∀ p, Closed (X0 i) p → Closed (X0 j) p → False := by
  obtain ⟨X0, hu, hI, hT, hccw, hAU, _⟩ := hD
  refine ⟨X0, hu, ?_⟩
  intro i j hi hj hcert p hpi hpj
  have hpi' := closed_of_interior_inclusion _ _ (hccw i hi).1 (fun q => (hI i hi q).mpr) p hpi
  have hpj' := closed_of_interior_inclusion _ _ (hccw j hj).1 (fun q => (hI j hj q).mpr) p hpj
  rcases hcert with hc|hc
  · exact certAny_closedDisjoint _ X Lay V (AdmW 4) C Γ hT i j hi hj hAU ds dr hC hΓ
      (hccw i hi).1 (hccw i hi).2 hc p hpi' hpj'
  · exact certAny_closedDisjoint _ X Lay V (AdmW 4) C Γ hT j i hj hi hAU ds dr hC hΓ
      (hccw j hj).1 (hccw j hj).2 hc p hpj' hpi'

end ConvexUnfolding.SectionJ.StrictRows

#print axioms ConvexUnfolding.SectionJ.StrictRows.record_rows_closed
