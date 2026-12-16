module
public import ConvexUnfolding.Nets.Tables.ReliefContactCoverageCheck
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coverage of incidence lists in short consecutive intervals

The two offsets come from the original rank table. Every incident partner
therefore belongs to one of the checked intervals for this corner.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

def neighborCheck (a i : Nat) := checkedPair a (quickCorner i)

theorem cover_from_neighbors (a lo n : Nat)
    (hlo : packed vertexStart 16 (rankOf a)=lo)
    (hhi : packed vertexStart 16 (rankOf a+1)=lo+n)
    (hc : (List.range' lo n).all (neighborCheck a)=true) : checkCoverage a=true := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro b hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  rw [hlo,hhi,Nat.add_sub_cancel_left] at hi
  simpa only [neighborCheck,quickCorner_eq] using (List.all_eq_true.mp hc i hi)

theorem cover_single {a : Nat} (h : checkCoverage a=true) :
    (List.range' a 1).all checkCoverage=true := by
  change (checkCoverage a && true)=true
  rw [h]
  rfl

#print axioms cover_from_neighbors
end ConvexUnfolding.SectionK.ReliefPackets.Winding
