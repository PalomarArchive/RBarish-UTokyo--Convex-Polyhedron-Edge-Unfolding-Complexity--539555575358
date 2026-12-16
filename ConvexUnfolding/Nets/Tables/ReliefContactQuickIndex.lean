module
public import ConvexUnfolding.Nets.Tables.ReliefContactPositions

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Direct witnesses for incidence and canonical directions at fixed atlas corners
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.ExteriorAtlas

def quickMembership (a : Nat) :=
  let lo := quickStart (rankOf a)
  let hi := quickStart (rankOf a+1)
  let offset := incidencePosition a
  decide (lo+offset<hi) && (quickCorner (lo+offset)==a)

def quickIndex (a : Nat) :=
  let r := dirRep (quickDir a)
  !(validFace a) || (quickMembership a && decide (r<37737 ∧ quickAngle a=quickAngle r) &&
    validFace r && slotValid (sheetOf a) (label (faceOf a) (cornerOf a)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
