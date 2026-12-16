module

public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Contact record checks through the literal trees

Twins of the packed record tables of `ReliefRecordLatticeData` that read the literal trees of
`ReliefLookupRecord`, and twins of `checkSlots`, `checkFace`, `checkAngle` and `checkTurn`. Each
check is first written as a function `…G` of the lookups it uses, which is the original check
by definition when applied to the original lookups; the twin applies it to the tree lookups and
the face label lookup of `ReliefLookupPair`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup (coordCodeWord faceCornerWord faceRootWord
  facePointWord faceVectorWord pointRepWord turnPointWord turnIdWord turnVectorWord turnSlotWord
  angleCornerWord angleIdWord slotAWord slotBWord slotEWord angleDenVal angleXVal angleYVal
  coordCodeW faceCornerW faceRootW facePointW faceVectorW pointRepW turnPointW turnIdW turnVectorW
  turnSlotW angleCornerW angleIdW slotAW slotBW slotEW angleDenV angleXV angleYV
  coordCodeW_tab faceCornerW_tab faceRootW_tab facePointW_tab faceVectorW_tab pointRepW_tab
  turnPointW_tab turnIdW_tab turnVectorW_tab turnSlotW_tab angleCornerW_tab angleIdW_tab slotAW_tab
  slotBW_tab slotEW_tab angleDenV_tab angleXV_tab angleYV_tab)

/-! ## Packed tables -/

def coordCodeWF : Nat → Nat := fun w => if w<320 then FastTable.get 0 coordCodeW w else coordCodeWord w
def coordCodeF (i : Nat) := Lookup.pk coordCodeWF 13 i
theorem coordCodeF_eq : coordCodeF = coordCode := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [coordCodeF, show coordCodeWF = coordCodeWord from coordCodeW_tab, Lookup.pk, coordCodeWord, coordCode, packed, h1, h2, h3, h4]

def faceCornerWF : Nat → Nat := fun w => if w<192 then FastTable.get 0 faceCornerW w else faceCornerWord w
def faceCornerF (i : Nat) := Lookup.pk faceCornerWF 16 i
theorem faceCornerF_eq : faceCornerF = faceCorner := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [faceCornerF, show faceCornerWF = faceCornerWord from faceCornerW_tab, Lookup.pk, faceCornerWord, faceCorner, packed, h1, h2, h3, h4]

def faceRootWF : Nat → Nat := fun w => if w<192 then FastTable.get 0 faceRootW w else faceRootWord w
def faceRootF (i : Nat) := Lookup.pk faceRootWF 2 i
theorem faceRootF_eq : faceRootF = faceRoot := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [faceRootF, show faceRootWF = faceRootWord from faceRootW_tab, Lookup.pk, faceRootWord, faceRoot, packed, h1, h2, h3, h4]

def facePointWF : Nat → Nat := fun w => if w<192 then FastTable.get 0 facePointW w else facePointWord w
def facePointF (i : Nat) := Lookup.pk facePointWF 9 i
theorem facePointF_eq : facePointF = facePoint := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [facePointF, show facePointWF = facePointWord from facePointW_tab, Lookup.pk, facePointWord, facePoint, packed, h1, h2, h3, h4]

def faceVectorWF : Nat → Nat := fun w => if w<192 then FastTable.get 0 faceVectorW w else faceVectorWord w
def faceVectorF (i : Nat) := Lookup.pk faceVectorWF 10 i
theorem faceVectorF_eq : faceVectorF = faceVector := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [faceVectorF, show faceVectorWF = faceVectorWord from faceVectorW_tab, Lookup.pk, faceVectorWord, faceVector, packed, h1, h2, h3, h4]

def pointRepWF : Nat → Nat := fun w => if w<32 then FastTable.get 0 pointRepW w else pointRepWord w
def pointRepF (i : Nat) := Lookup.pk pointRepWF 16 i
theorem pointRepF_eq : pointRepF = pointRep := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [pointRepF, show pointRepWF = pointRepWord from pointRepW_tab, Lookup.pk, pointRepWord, pointRep, packed, h1, h2, h3, h4]

def turnPointWF : Nat → Nat := fun w => if w<64 then FastTable.get 0 turnPointW w else turnPointWord w
def turnPointF (i : Nat) := Lookup.pk turnPointWF 9 i
theorem turnPointF_eq : turnPointF = turnPoint := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [turnPointF, show turnPointWF = turnPointWord from turnPointW_tab, Lookup.pk, turnPointWord, turnPoint, packed, h1, h2, h3, h4]

def turnIdWF : Nat → Nat := fun w => if w<64 then FastTable.get 0 turnIdW w else turnIdWord w
def turnIdF (i : Nat) := Lookup.pk turnIdWF 5 i
theorem turnIdF_eq : turnIdF = turnId := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [turnIdF, show turnIdWF = turnIdWord from turnIdW_tab, Lookup.pk, turnIdWord, turnId, packed, h1, h2, h3, h4]

def turnVectorWF : Nat → Nat := fun w => if w<64 then FastTable.get 0 turnVectorW w else turnVectorWord w
def turnVectorF (i : Nat) := Lookup.pk turnVectorWF 12 i
theorem turnVectorF_eq : turnVectorF = turnVector := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [turnVectorF, show turnVectorWF = turnVectorWord from turnVectorW_tab, Lookup.pk, turnVectorWord, turnVector, packed, h1, h2, h3, h4]

def turnSlotWF : Nat → Nat := fun w => if w<288 then FastTable.get 0 turnSlotW w else turnSlotWord w
def turnSlotF (i : Nat) := Lookup.pk turnSlotWF 11 i
theorem turnSlotF_eq : turnSlotF = turnSlot := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [turnSlotF, show turnSlotWF = turnSlotWord from turnSlotW_tab, Lookup.pk, turnSlotWord, turnSlot, packed, h1, h2, h3, h4]

def angleCornerWF : Nat → Nat := fun w => if w<96 then FastTable.get 0 angleCornerW w else angleCornerWord w
def angleCornerF (i : Nat) := Lookup.pk angleCornerWF 16 i
theorem angleCornerF_eq : angleCornerF = angleCorner := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [angleCornerF, show angleCornerWF = angleCornerWord from angleCornerW_tab, Lookup.pk, angleCornerWord, angleCorner, packed, h1, h2, h3, h4]

def angleIdWF : Nat → Nat := fun w => if w<96 then FastTable.get 0 angleIdW w else angleIdWord w
def angleIdF (i : Nat) := Lookup.pk angleIdWF 11 i
theorem angleIdF_eq : angleIdF = angleId := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [angleIdF, show angleIdWF = angleIdWord from angleIdW_tab, Lookup.pk, angleIdWord, angleId, packed, h1, h2, h3, h4]

def slotAWF : Nat → Nat := fun w => if w<1024 then FastTable.get 0 slotAW w else slotAWord w
def slotAF (i : Nat) := Lookup.pk slotAWF 13 i
theorem slotAF_eq : slotAF = slotA := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [slotAF, show slotAWF = slotAWord from slotAW_tab, Lookup.pk, slotAWord, slotA, packed, h1, h2, h3, h4]

def slotBWF : Nat → Nat := fun w => if w<1024 then FastTable.get 0 slotBW w else slotBWord w
def slotBF (i : Nat) := Lookup.pk slotBWF 13 i
theorem slotBF_eq : slotBF = slotB := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [slotBF, show slotBWF = slotBWord from slotBW_tab, Lookup.pk, slotBWord, slotB, packed, h1, h2, h3, h4]

def slotEWF : Nat → Nat := fun w => if w<1024 then FastTable.get 0 slotEW w else slotEWord w
def slotEF (i : Nat) := Lookup.pk slotEWF 12 i
theorem slotEF_eq : slotEF = slotE := by
  funext i
  have h1 : i/32768 = i/32/1024 := by omega
  have h2 : i/1024%32 = i/32/32%32 := by omega
  have h3 : i%1024/32 = i/32%32 := by omega
  have h4 : i%1024%32 = i%32 := by omega
  simp only [slotEF, show slotEWF = slotEWord from slotEW_tab, Lookup.pk, slotEWord, slotE, packed, h1, h2, h3, h4]

def angleDenF : Nat → Nat := fun w => if w<1664 then FastTable.get 0 angleDenV w else angleDenVal w
theorem angleDenF_eq : angleDenF = angleDen := angleDenV_tab

def angleXF : Nat → Int := fun w => if w<1664 then FastTable.get 0 angleXV w else angleXVal w
theorem angleXF_eq : angleXF = angleX := angleXV_tab

def angleYF : Nat → Int := fun w => if w<1664 then FastTable.get 0 angleYV w else angleYVal w
theorem angleYF_eq : angleYF = angleY := angleYV_tab

/-! ## Points and directions -/

def pointOfF (v : Nat) := placedPoint (sheetOf v) (Lookup.labelF (faceOf v) (cornerOf v))

theorem pointOfF_eq : pointOfF = pointOf := by
  funext v; simp only [pointOfF, pointOf, Lookup.labelF_eq]

def contactDirectionF (e : Nat) :=
  normalized (sub2 (placedPoint (sheetOf e) (Lookup.labelF (faceOf e) (cornerOf e)))
    (placedPoint (sheetOf e) (Lookup.labelF (faceOf e) ((cornerOf e+1)%3))))

theorem contactDirectionF_eq : contactDirectionF = contactDirection := by
  funext e
  simp only [contactDirectionF, contactDirection, edgeDirection, trianglePoint, Lookup.labelF_eq]

/-! ## Checks as functions of their lookups -/

def velocityG (coordCode : Nat → Nat) (i : Nat) : ZVelocity :=
  if i=0 then ((0,0),(0,0)) else
    ((scalarZ (coordCode (4*i)),scalarZ (coordCode (4*i+1))),
      (scalarZ (coordCode (4*i+2)),scalarZ (coordCode (4*i+3))))

def checkSlotsG (slotA slotB slotE faceCorner faceRoot facePoint angleCorner turnSlot turnPoint turnId
    entry : Nat → Nat) (i : Nat) :=
  let a := slotA i
  let b := slotB i
  let e := slotE i
  decide (a<faceCount ∧ b<faceCount ∧ e<axisCount ∧ faceCorner a=entry i % 65536 ∧
    faceRoot a=entry i >>> 48 ∧ faceCorner b=(entry i >>> 16) % 65536 ∧ faceRoot b=0 ∧
    facePoint a=facePoint b ∧ angleCorner e=(entry i >>> 32) % 65536) &&
  (termsOn (sheetOf (entry i % 65536)) (sheetOf ((entry i >>> 16) % 65536))).all fun n =>
    let t := turnSlot (29*facePoint (slotA i)+n)
    decide (t<turnCount ∧ turnPoint t=facePoint a ∧ turnId t=n)

theorem checkSlots_G : checkSlots = checkSlotsG slotA slotB slotE faceCorner faceRoot facePoint
    angleCorner turnSlot turnPoint turnId entry := rfl

def checkFaceG (faceCorner faceRoot faceVector facePoint pointRep coordCode : Nat → Nat)
    (pointOf : Nat → Q2) (k : Nat) :=
  decide (vector (fun b => atPoint (sheetOf (faceCorner k)) (faceOf (faceCorner k)) (faceRoot k) b
      (pointOf (faceCorner k)))=readVelocity G (velocityG coordCode (faceVector k)) ∧
    pointOf (faceCorner k)=pointOf (pointRep (facePoint k)))

theorem checkFace_G : checkFace = checkFaceG faceCorner faceRoot faceVector facePoint pointRep coordCode
    pointOf := rfl

def checkAngleG (angleCorner angleId : Nat → Nat) (angleDen : Nat → Nat) (angleX angleY : Nat → Int)
    (contactDirection : Nat → Q2) (k : Nat) :=
  decide (0<angleDen (angleId k) ∧
    contactDirection (angleCorner k)=readPair (angleDen (angleId k)) (angleX (angleId k),angleY (angleId k)))

theorem checkAngle_G : checkAngle = checkAngleG angleCorner angleId angleDen angleX angleY
    contactDirection := rfl

def checkTurnG (pointRep turnPoint turnId turnVector coordCode : Nat → Nat) (pointOf : Nat → Q2)
    (k : Nat) :=
  decide (turn (pointOf (pointRep (turnPoint k))) (turnId k)=readVelocity G (velocityG coordCode (turnVector k)))

theorem checkTurn_G : checkTurn = checkTurnG pointRep turnPoint turnId turnVector coordCode pointOf := rfl

/-! ## Twins -/

def checkSlotsF := checkSlotsG slotAF slotBF slotEF faceCornerF faceRootF facePointF angleCornerF
  turnSlotF turnPointF turnIdF Lookup.entryF
def checkFaceF := checkFaceG faceCornerF faceRootF faceVectorF facePointF pointRepF coordCodeF pointOfF
def checkAngleF := checkAngleG angleCornerF angleIdF angleDenF angleXF angleYF contactDirectionF
def checkTurnF := checkTurnG pointRepF turnPointF turnIdF turnVectorF coordCodeF pointOfF

theorem checkSlotsF_eq : checkSlotsF = checkSlots := by
  rw [checkSlots_G]; unfold checkSlotsF
  rw [slotAF_eq, slotBF_eq, slotEF_eq, faceCornerF_eq, faceRootF_eq, facePointF_eq, angleCornerF_eq,
    turnSlotF_eq, turnPointF_eq, turnIdF_eq, Lookup.entryF_eq]

theorem checkFaceF_eq : checkFaceF = checkFace := by
  rw [checkFace_G]; unfold checkFaceF
  rw [faceCornerF_eq, faceRootF_eq, faceVectorF_eq, facePointF_eq, pointRepF_eq, coordCodeF_eq, pointOfF_eq]

theorem checkAngleF_eq : checkAngleF = checkAngle := by
  rw [checkAngle_G]; unfold checkAngleF
  rw [angleCornerF_eq, angleIdF_eq, angleDenF_eq, angleXF_eq, angleYF_eq, contactDirectionF_eq]

theorem checkTurnF_eq : checkTurnF = checkTurn := by
  rw [checkTurn_G]; unfold checkTurnF
  rw [pointRepF_eq, turnPointF_eq, turnIdF_eq, turnVectorF_eq, coordCodeF_eq, pointOfF_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
