module

public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Raw gradient checks through the literal trees

Twins of `coarseSlopeCheck`, `Tiny.slopeCheck` and `rawCheck` that read the face triples, the
footprint corners, the raw heights and the old slope codes from literal trees instead of walking
the face list, the footprint chunks and the height table. Each check is written as a function
`…G` of its lookups, equal to the original by definition; the twin applies it to the tree
lookups.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)

def F0F (q : Nat) : Tri := FastTable.get (0,0,0) f0T q

theorem F0F_eq : F0F = F0 := by
  funext q; simp only [F0F, f0T_eq, FastTable.get_ofList, F0]

def oiF : Nat → Int × Int := fun w => if w<901 then FastTable.get (0,0) oiT w else oiVal w
/-- Constant coefficient of the height record of vertex `w`. -/
def h0Val (w : Nat) : Int := (ConvexUnfolding.SectionJ.Registered.heightRecord w).h0.val
/-- Tiny-star coefficient of the height record of vertex `w`. -/
def gVal (w : Nat) : Int := (ConvexUnfolding.SectionJ.Registered.heightRecord w).g.val

def h0F (w : Nat) : Int := FastTable.get 0 h0T w
def gF (w : Nat) : Int := FastTable.get 0 gT w

theorem oiF_eq : oiF = originalInt := oiT_tab
theorem h0F_eq : h0F = h0Val := by
  funext w
  simp only [h0F, h0Val, h0T_eq, FastTable.get_ofList, ConvexUnfolding.SectionJ.Registered.heightRecord,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ConvexUnfolding.SectionH.FixedSupport.Cert.vtab[w]? <;> rfl

theorem gF_eq : gF = gVal := by
  funext w
  simp only [gF, gVal, gT_eq, FastTable.get_ofList, ConvexUnfolding.SectionJ.Registered.heightRecord,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ConvexUnfolding.SectionH.FixedSupport.Cert.vtab[w]? <;> rfl

def rawPointF (v : Nat) := scaledPoint footprintDen (oiF v)

theorem rawPointF_eq : rawPointF = rawPoint := by
  funext v; simp only [rawPointF, rawPoint, oiF_eq]

/-! ## Heights as functions of their coefficient lookups -/

def coarseRawG (hv : Nat → Int) (w : Nat) : Rat := ((hv w : Int) : Rat)/(glob.dh:Rat)
def tinyRawG (gv : Nat → Int) (w : Nat) : Rat :=
  if oldLabel w then ((gv w : Int) : Rat)/(glob.dh:Rat) else 0
def basicHeightG (c : Nat → Rat) (b w : Nat) : Rat := if b=0 then c w else rawHat (b-1) w

theorem coarseRaw_G : coarseRaw = coarseRawG h0Val := rfl
theorem tinyRaw_G : tinyRaw = tinyRawG gVal := rfl
theorem basicHeight_G : basicHeight = basicHeightG coarseRaw := rfl

/-! ## Checks as functions of their lookups -/

def coarseG (F0 : Nat → Tri) (P : Nat → Q2) (c t : Nat → Rat) (q : Nat) :=
  let f := F0 q
  gradBoxB (gradient P c f) 2 && gradBoxB (gradient P t f) (8/(2:Rat)^768)

theorem coarse_G : coarseSlopeCheck = coarseG F0 rawPoint coarseRaw tinyRaw := rfl

def slopeG (F0 : Nat → Tri) (P : Nat → Q2) (c : Nat → Rat) (faceCode vertexCode : Nat → Nat)
    (q : Nat) : Bool :=
  let f := F0 q
  let k := faceCode q
  let corners := [f.1,f.2.1,f.2.2]
  let anyTiny := corners.any fun w => decide (Tiny.supported w)
  decide (gradient P c f=(FastTable.ag Tiny.oldSlopes (k)).getD (0,0)) &&
  corners.all (fun w => !decide (Tiny.supported w) || vertexCode w==k) &&
  (!anyTiny || corners.all (fun w => decide (w≠78 ∧ w≠79 ∧ w≠148)))

theorem slope_G : Tiny.slopeCheck = slopeG F0 rawPoint coarseRaw
    (fun q => (FastTable.ag Tiny.oldFaceCode q).getD 0)
    (fun w => (FastTable.ag Tiny.oldVertexCode w).getD 0) := rfl

def rawG (F0 : Nat → Tri) (P : Nat → Q2) (bh : Nat → Nat → Rat) (q : Nat) : Bool :=
  (List.range 4).all (fun b => decide (gradient P (bh b) (F0 q)=rawSlope (rawClass q) b))

theorem raw_G : rawCheck = rawG F0 rawPoint basicHeight := rfl

/-! ## Twins -/

def coarseRawF := coarseRawG h0F
def coarseSlopeCheckF := coarseG F0F rawPointF coarseRawF (tinyRawG gF)
def slopeCheckF := slopeG F0F rawPointF coarseRawF (FastTable.get 0 oldFaceT) (FastTable.get 0 oldVertexT)
def rawCheckF := rawG F0F rawPointF (basicHeightG coarseRawF)

theorem coarseSlopeCheckF_eq : coarseSlopeCheckF = coarseSlopeCheck := by
  rw [coarse_G, coarseRaw_G, tinyRaw_G]; unfold coarseSlopeCheckF coarseRawF
  rw [F0F_eq, rawPointF_eq, h0F_eq, gF_eq]

theorem slopeCheckF_eq : slopeCheckF = Tiny.slopeCheck := by
  rw [slope_G, coarseRaw_G]; unfold slopeCheckF coarseRawF
  have e1 : FastTable.get 0 oldFaceT = fun q => (FastTable.ag Tiny.oldFaceCode q).getD 0 :=
    funext (get_flat _ _ oldFaceT_eq)
  have e2 : FastTable.get 0 oldVertexT = fun w => (FastTable.ag Tiny.oldVertexCode w).getD 0 :=
    funext (get_flat _ _ oldVertexT_eq)
  rw [F0F_eq, rawPointF_eq, h0F_eq, e1, e2]

theorem rawCheckF_eq : rawCheckF = rawCheck := by
  rw [raw_G, basicHeight_G, coarseRaw_G]; unfold rawCheckF coarseRawF
  rw [F0F_eq, rawPointF_eq, h0F_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
