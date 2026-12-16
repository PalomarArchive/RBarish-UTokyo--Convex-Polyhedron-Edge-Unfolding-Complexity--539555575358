module

public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecord2Check

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Record tag, turn mask and integer face link checks through the literal trees

Twins of `recordTagMatches`, `maskSlots` and `integerFaceLink`. As in `ReliefLookupRecordFast`,
each check is written as a function `…G` of its lookups, equal to the original by definition, and
the twin applies it to lookups that read literal trees.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup (faceTagWord faceTagW faceTagW_tab
  faceClassT faceClassT_eq faceRepT faceRepT_eq validMaskT validMaskT_eq)

def faceTagWF : Nat → Nat := fun w => if w<176 then FastTable.get 0 faceTagW w else faceTagWord w
def faceTagF (i : Nat) := Lookup.pk faceTagWF 27 i

theorem faceTagF_eq : faceTagF = faceTag := by
  funext i
  have h1 : i/512 = i/32/16 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [faceTagF, show faceTagWF = faceTagWord from faceTagW_tab, Lookup.pk, faceTagWord,
    faceTag, packed, h1, h3, h4]

def faceClassF (i : Nat) := Lookup.pk (FastTable.get 0 faceClassT) 11 i
def faceRepF (j : Nat) := Lookup.pk (FastTable.get 0 faceRepT) 13 j
def validMaskF (p : Nat) := FastTable.get 0 validMaskT p

theorem faceClassF_eq : faceClassF = faceClass := by
  funext i; simp only [faceClassF, faceClass, Lookup.pk, packed, Lookup.get_flat _ _ faceClassT_eq]

theorem faceRepF_eq : faceRepF = faceRepresentative := by
  funext i; simp only [faceRepF, faceRepresentative, Lookup.pk, packed, Lookup.get_flat _ _ faceRepT_eq]

theorem validMaskF_eq : validMaskF = validMask := by
  funext p; simp only [validMaskF, validMask, Lookup.get_flat _ _ validMaskT_eq]

theorem slopeCodeF_eq : Lookup.pk (FastTable.get 0 Lookup.slT) 7 = packed slopeCode 7 := by
  funext i; simp only [Lookup.pk, packed, Lookup.get_flat _ _ Lookup.slT_eq]

theorem potentialCodeF_eq : Lookup.pk (FastTable.get 0 Lookup.potT) 7 = packed potentialCode 7 := by
  funext i; simp only [Lookup.pk, packed, Lookup.get_flat _ _ Lookup.potT_eq]

def chartCornerIntF (v : Nat) :=
  footprintI (sheetOf v) (HGT.corner (FastTable.get (0,0,0) Lookup.f0T (faceOf v)) (cornerOf v))

theorem chartCornerIntF_eq : chartCornerIntF = chartCornerInt := by
  funext v
  simp only [chartCornerIntF, chartCornerInt, lkF, Lookup.f0T_eq, FastTable.get_ofList, F0]

/-! ## Checks as functions of their lookups -/

def recordTagG (slotA slotB slotE faceTag angleCorner entry : Nat → Nat) (i : Nat) : Bool :=
  let a := slotA i
  let b := slotB i
  let e := slotE i
  let u := faceTag a
  let v := faceTag b
  let z := u%65536 + (v%65536)*65536 + angleCorner e * 4294967296 + (u/65536%4)*281474976710656
  decide (a<faceCount ∧ b<faceCount ∧ e<axisCount ∧ v/65536%4=0 ∧ u/262144=v/262144 ∧ entry i=z)

theorem recordTag_G : recordTagMatches = recordTagG slotA slotB slotE faceTag angleCorner entry := rfl

def maskSlotsG (slotA slotB slotE faceCorner faceRoot facePoint angleCorner entry validMask : Nat → Nat)
    (i : Nat) : Bool :=
  let a := slotA i
  let b := slotB i
  let e := slotE i
  let j := sheetOf (entry i % 65536)
  let k := sheetOf ((entry i >>> 16) % 65536)
  let r := facePoint a
  let m := neededMask j k
  decide (a<faceCount ∧ b<faceCount ∧ e<axisCount ∧ faceCorner a=entry i % 65536 ∧
    faceRoot a=entry i >>> 48 ∧ faceCorner b=(entry i >>> 16) % 65536 ∧ faceRoot b=0 ∧
    facePoint a=facePoint b ∧ angleCorner e=(entry i >>> 32) % 65536) &&
  decide (j<7 ∧ k<7 ∧ r<pointCount ∧ m &&& validMask r=m)

theorem maskSlots_G : maskSlots = maskSlotsG slotA slotB slotE faceCorner faceRoot facePoint
    angleCorner entry validMask := rfl

def faceLinkG (faceClass faceRep faceCorner faceRoot facePoint faceVector pointRep slope potential :
    Nat → Nat) (chartCornerInt : Nat → Int × Int) (i : Nat) :=
  let j := faceClass i
  let r := faceRep j
  let a := faceCorner i
  let b := faceCorner r
  decide (j<faceClassCount ∧ faceRoot i=faceRoot r ∧ facePoint i=facePoint r ∧
    faceVector i=faceVector r ∧ slope (a/3)=slope (b/3) ∧
    potential (a/3)=potential (b/3) ∧
    chartCornerInt a=chartCornerInt (pointRep (facePoint i)))

theorem faceLink_G : integerFaceLink = faceLinkG faceClass faceRepresentative faceCorner faceRoot
    facePoint faceVector pointRep (packed slopeCode 7) (packed potentialCode 7) chartCornerInt := rfl

/-! ## Twins -/

def recordTagF := recordTagG slotAF slotBF slotEF faceTagF angleCornerF Lookup.entryF
def maskSlotsF := maskSlotsG slotAF slotBF slotEF faceCornerF faceRootF facePointF angleCornerF
  Lookup.entryF validMaskF
def faceLinkF := faceLinkG faceClassF faceRepF faceCornerF faceRootF facePointF faceVectorF pointRepF
  (Lookup.pk (FastTable.get 0 Lookup.slT) 7) (Lookup.pk (FastTable.get 0 Lookup.potT) 7) chartCornerIntF

theorem recordTagF_eq : recordTagF = recordTagMatches := by
  rw [recordTag_G]; unfold recordTagF
  rw [slotAF_eq, slotBF_eq, slotEF_eq, faceTagF_eq, angleCornerF_eq, Lookup.entryF_eq]

theorem maskSlotsF_eq : maskSlotsF = maskSlots := by
  rw [maskSlots_G]; unfold maskSlotsF
  rw [slotAF_eq, slotBF_eq, slotEF_eq, faceCornerF_eq, faceRootF_eq, facePointF_eq, angleCornerF_eq,
    Lookup.entryF_eq, validMaskF_eq]

theorem faceLinkF_eq : faceLinkF = integerFaceLink := by
  rw [faceLink_G]; unfold faceLinkF
  rw [faceClassF_eq, faceRepF_eq, faceCornerF_eq, faceRootF_eq, facePointF_eq, faceVectorF_eq,
    pointRepF_eq, slopeCodeF_eq, potentialCodeF_eq, chartCornerIntF_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.Fast
