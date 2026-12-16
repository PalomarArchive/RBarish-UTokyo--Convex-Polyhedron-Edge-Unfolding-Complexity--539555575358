module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntries
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

def entryShape (i : Nat) : Bool :=
  let a := entryA i
  let b := entryB i
  let e := entryE i
  decide (a<37737 ∧ b<37737 ∧ e<37737) && validFace a && validFace b && validFace e

end ConvexUnfolding.SectionK.ReliefPackets.Winding
