module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProjection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Chart corners and the exact input of the contact certificate
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

def pack (j f k : Nat) := 3*(1797*j+f)+k
def sheetOf (v : Nat) := (v/3)/1797
def faceOf (v : Nat) := (v/3)%1797
def cornerOf (v : Nat) := v%3
def label (f k : Nat) := HGT.corner (F0 f) k
def pointOf (v : Nat) := placedPoint (sheetOf v) (label (faceOf v) (cornerOf v))
def rankOf (v : Nat) := rankAt (sheetOf v) (label (faceOf v) (cornerOf v))

def trianglePoint (v k : Nat) := placedPoint (sheetOf v) (label (faceOf v) k)
def edgeDirection (v k : Nat) := sub2 (trianglePoint v k) (trianglePoint v ((k+1)%3))

def rootCompatible (v c : Nat) := (List.range 3).all (fun i => !(faceOf v==rootId i) || (c==i))

def sideLE (v : Nat) (p dir : Q2) := (List.range 3).all (fun i => decide (det2 dir (sub2 (trianglePoint v i) p)≤0))
def sideGE (v : Nat) (p dir : Q2) := (List.range 3).all (fun i => decide (0≤det2 dir (sub2 (trianglePoint v i) p)))
def supportsAt (a b : Nat) (p dir : Q2) :=
  (sideLE a p dir && sideGE b p dir) || (sideLE b p dir && sideGE a p dir)

def horizontalSource (a b : Nat) (dir : Q2) :=
  sheetOf a==6 && sheetOf b==6 && decide (label (faceOf a) (cornerOf a)<2) && decide (dir.2=0)

def caseAxis (a b : Nat) (onFirst : Bool) (k : Nat) := edgeDirection (if onFirst then a else b) k
def caseValid (a b : Nat) (onFirst : Bool) (k c d : Nat) : Bool :=
  let dir := caseAxis a b onFirst k
  !(a/3==b/3) && ((sheetOf a==6) || !(sheetOf a==sheetOf b)) &&
  rootCompatible a c && rootCompatible b d && supportsAt a b (pointOf a) dir &&
  !(horizontalSource a b dir)

def casePass (a b : Nat) (onFirst : Bool) (k c d : Nat) : Bool :=
  passes (sheetOf a) (faceOf a) c (sheetOf b) (faceOf b) d (pointOf a) (normalized (caseAxis a b onFirst k))

theorem unpack (j f k : Nat) (hf : f<1797) (hk : k<3) :
    sheetOf (pack j f k)=j ∧ faceOf (pack j f k)=f ∧ cornerOf (pack j f k)=k := by
  simp only [sheetOf,faceOf,cornerOf,pack]
  omega

end ConvexUnfolding.SectionK.ReliefPackets.Winding
