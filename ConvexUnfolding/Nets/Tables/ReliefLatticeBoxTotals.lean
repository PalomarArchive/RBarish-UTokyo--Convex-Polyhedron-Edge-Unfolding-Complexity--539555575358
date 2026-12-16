module
public import ConvexUnfolding.Nets.Tables.ReliefLatticeBox
public import ConvexUnfolding.Nets.Tables.ReliefWindingLattice

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Indexed sums for the two coordinates of an integer box
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

theorem boxValue_totals (cs : List RangeColumn) (z : Nat → Int) :
    boxValue cs z = (
      total cs.length (fun i => z i*(cs[i]?.getD default).slope),
      total cs.length (fun i => z i*(cs[i]?.getD default).offset)) := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    simp only [boxValue,List.length_cons,total_head,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,ih]

end ConvexUnfolding.SectionK.WindingGap.Lattice
