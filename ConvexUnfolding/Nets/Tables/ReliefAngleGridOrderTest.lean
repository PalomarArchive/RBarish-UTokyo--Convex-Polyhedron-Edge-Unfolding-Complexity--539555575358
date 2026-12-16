module
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verified integer directions and order on the common footprint lattice
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
def fixedRepresentative (i : Nat) := packed angleRepresentatives 16 i

def positiveRay (i : Nat) : Int × Int :=
  let q := numericRay (fixedRepresentative i)
  if q.1<0 then (-q.1,-q.2) else q

def numericOrderCheck (i : Nat) :=
  let a := positiveRay i
  let b := positiveRay (i+1)
  decide (0<a.1 ∧ 0<b.1 ∧ a.2*b.1<b.2*a.1)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
