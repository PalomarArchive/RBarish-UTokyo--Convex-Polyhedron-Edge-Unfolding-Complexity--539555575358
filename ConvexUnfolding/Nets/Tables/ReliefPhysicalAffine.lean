module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalAffineData
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegralBinding
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact affine evaluation of the physical face and turn velocities
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

def makeAffine (g : Nat → Q2) (k : Nat → Rat × Q2) : Affine :=
  (vector (fun b => (k b).2),
   vector (fun b => let a := g b; (a.1*a.1/2,a.1*a.2/2+(k b).1)),
   vector (fun b => let a := g b; (a.1*a.2/2-(k b).1,a.2*a.2/2)))

def evalAffine (a : Affine) (p : Q2) : Velocity :=
  let linear := fun u v w : Coeff => add2 (add2 u (scale2 p.1 v)) (scale2 p.2 w)
  (linear a.1.1 a.2.1.1 a.2.2.1,linear a.1.2 a.2.1.2 a.2.2.2)

def shapeGrad (s b : Nat) : Q2 := (coeff slopes (8*s+2*b), coeff slopes (8*s+2*b+1))
def shapeShift (s c b : Nat) :=
  addTriple (subTriple (rootField c b) (potential 6 (rootId c) b)) (getTriple pots s b)
def actualAffine (i : Nat) : Affine :=
  if i<141 then
    let k := shapeTag i
    makeAffine (shapeGrad k.1) (shapeShift k.2.1 k.2.2)
  else makeAffine (fun _ => (0,0)) (generator (i-141))
def validAffine (i : Nat) : Bool := decide (actualAffine i=affineValue i)
def fastRepFace (j : Nat) : Bool :=
  let r := faceRepresentative j
  let a := faceCorner r
  let m := faceShape j
  let k := shapeTag m
  let codes := HingeIntegral.affineCodes (a/3)
  decide (m<141 ∧ k=(codes.1,codes.2,faceRoot r) ∧
    evalAffine (affineValue m) (scaledPoint latticeDen (chartCornerInt a))=readVelocity G (velocityZ (faceVector r)) ∧
    chartCornerInt a=chartCornerInt (pointRep (facePoint r)))
def fastTurn (i : Nat) : Bool :=
  let n := turnId i
  decide (n<29 ∧ evalAffine (affineValue (141+n)) (scaledPoint latticeDen (chartCornerInt (pointRep (turnPoint i))))=
    readVelocity G (velocityZ (turnVector i)))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
