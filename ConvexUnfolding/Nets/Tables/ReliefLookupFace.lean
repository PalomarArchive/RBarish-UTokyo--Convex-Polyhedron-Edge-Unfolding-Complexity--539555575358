module

public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefLookupCoefCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Face and turn velocity checks with tree lookups of the potential and slope coefficients

`atPoint`, `potential`, `slope`, `generator` and `turn` written as functions of the coefficient
and code lookups they use (equal to the originals by definition), and twins of `checkFace`,
`repFaceCheck` and `checkTurn` that read the coefficients, the potential and slope codes and the
record tables from literal trees.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.WindingGap

def coF (k : Nat) : Rat := FastTable.get 0 Lookup.coefT k

theorem coF_eq : coF = fun k => (FastTable.ag coefficients k).getD 0 := by
  funext k
  rw [coF, Lookup.coefT_eq, FastTable.get_ofList, FastTable.ag_array, FastTable.getD_eq,
    Array.getElem?_toList]

def getTripleG (co : Nat → Rat) (tab : Array Nat) (r b : Nat) : Rat × Q2 :=
  let i := 12*r+3*b
  (co (packed tab 10 i),co (packed tab 10 (i+1)),co (packed tab 10 (i+2)))

def potentialG (co : Nat → Rat) (pc : Nat → Nat) (j f b : Nat) := getTripleG co pots (pc (1797*j+f)) b

def slopeG (co : Nat → Rat) (sc : Nat → Nat) (j f b : Nat) : Q2 :=
  let i := 8*(sc (1797*j+f))+2*b
  (co (packed slopes 10 i),co (packed slopes 10 (i+1)))

def rootFieldG (slope : Nat → Nat → Nat → Q2) (c b : Nat) : Rat × Q2 :=
  let ph := if b=0 then refPhase fpPt c else tripleZero
  let r := rootId c
  (ph.1,sub2 ph.2 (HGT.strain (slope 6 r b) (placedPoint 6 c)))

def atPointG (potential : Nat → Nat → Nat → Rat × Q2) (slope : Nat → Nat → Nat → Q2)
    (j f c b : Nat) (w : Q2) :=
  let p := addTriple (subTriple (rootFieldG slope c b) (potential 6 (rootId c) b)) (potential j f b)
  rigidAt (slope j f b) p w

def turnG (co : Nat → Rat) (p : Q2) (i : Nat) : Velocity := vector (fun b =>
  let v := getTripleG co turns i b
  HGT.killing v.1 v.2 p)

theorem atPoint_G : atPoint = atPointG
    (potentialG (fun k => (FastTable.ag coefficients k).getD 0) (packed potentialCode 7))
    (slopeG (fun k => (FastTable.ag coefficients k).getD 0) (packed slopeCode 7)) := rfl

theorem turn_G : turn = turnG (fun k => (FastTable.ag coefficients k).getD 0) := rfl

def checkFaceG2 (atP : Nat → Nat → Nat → Nat → Q2 → Q2)
    (faceCorner faceRoot faceVector facePoint pointRep coordCode : Nat → Nat)
    (pointOf : Nat → Q2) (k : Nat) :=
  decide (vector (fun b => atP (sheetOf (faceCorner k)) (faceOf (faceCorner k)) (faceRoot k) b
      (pointOf (faceCorner k)))=readVelocity G (velocityG coordCode (faceVector k)) ∧
    pointOf (faceCorner k)=pointOf (pointRep (facePoint k)))

theorem checkFace_G2 : checkFace = checkFaceG2 atPoint faceCorner faceRoot faceVector facePoint
    pointRep coordCode pointOf := rfl

def checkTurnG2 (turn : Q2 → Nat → Velocity) (pointRep turnPoint turnId turnVector coordCode : Nat → Nat)
    (pointOf : Nat → Q2) (k : Nat) :=
  decide (turn (pointOf (pointRep (turnPoint k))) (turnId k)=readVelocity G (velocityG coordCode (turnVector k)))

theorem checkTurn_G2 : checkTurn = checkTurnG2 turn pointRep turnPoint turnId turnVector coordCode
    pointOf := rfl

def atPointF := atPointG (potentialG coF (Lookup.pk (FastTable.get 0 Lookup.potT) 7))
  (slopeG coF (Lookup.pk (FastTable.get 0 Lookup.slT) 7))

theorem atPointF_eq : atPointF = atPoint := by
  rw [atPoint_G]; unfold atPointF; rw [coF_eq, potentialCodeF_eq, slopeCodeF_eq]

def checkFaceF2 := checkFaceG2 atPointF faceCornerF faceRootF faceVectorF facePointF pointRepF
  coordCodeF pointOfF
def repFaceCheckF2 (j : Nat) := checkFaceF2 (faceRepF j)
def checkTurnF2 := checkTurnG2 (turnG coF) pointRepF turnPointF turnIdF turnVectorF coordCodeF pointOfF

theorem checkFaceF2_eq : checkFaceF2 = checkFace := by
  rw [checkFace_G2]; unfold checkFaceF2
  rw [atPointF_eq, faceCornerF_eq, faceRootF_eq, faceVectorF_eq, facePointF_eq, pointRepF_eq,
    coordCodeF_eq, pointOfF_eq]

theorem repFaceCheckF2_eq : repFaceCheckF2 = repFaceCheck := by
  funext j; simp only [repFaceCheckF2, repFaceCheck, checkFaceF2_eq, faceRepF_eq]

theorem checkTurnF2_eq : checkTurnF2 = checkTurn := by
  rw [checkTurn_G2, turn_G]; unfold checkTurnF2
  rw [coF_eq, pointRepF_eq, turnPointF_eq, turnIdF_eq, turnVectorF_eq, coordCodeF_eq, pointOfF_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
