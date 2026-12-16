module
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Representatives agree with the prechecked corner and direction tables
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

def quickTagTest (i : Nat) :=
  wordTag i==quickKey (entryA i) (entryB i) (entryE i) (entryC i) && decide (entryC i<4)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
