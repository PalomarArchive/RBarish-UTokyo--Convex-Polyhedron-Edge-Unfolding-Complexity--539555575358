module

public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefLookupDeltasCheck
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Edge angle, angle order and edge delta checks through the literal trees

Twins of `numericRay`, `numericAngleCheck`, `numericOrderCheck` and `deltaCheck` that read the
cached deltas from the literal tree of `ReliefLookupDeltas` and the angle words from the trees of
`ReliefLookupTrees`, each proved equal to the original.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

def deltaF : Nat → Int × Int := fun w => if w<5504 then FastTable.get (0,0) dgT w else dgVal w

theorem deltaF_eq : deltaF = cachedDelta := dgT_tab

def rayF (e : Nat) : Int × Int :=
  let d := deltaF (3*faceOf e+cornerOf e)
  let r := rule (sheetOf e)
  (d.1*r.a.1+d.2*r.b.1,d.1*r.a.2+d.2*r.b.2)

theorem rayF_eq : rayF = numericRay := by
  funext e; simp only [rayF, numericRay, deltaF_eq]

def angleCheckF (e : Nat) :=
  !(validFace e) || (let i := angleF e
    let p := rayF e
    let v := i==lastAngle
    let t := if v then p.2 else p.1
    decide (i≤lastAngle) && (if positiveF e then decide (0<t) else decide (t<0)) &&
      (if v then p.1==0 else
        let q := rayF (arepF i)
        q.1 != 0 && p.2*q.1 == p.1*q.2))

theorem angleCheckF_eq : angleCheckF = numericAngleCheck := by
  funext e; simp only [angleCheckF, numericAngleCheck, rayF_eq, angleF_eq, positiveF_eq, arepF_eq]

def positiveRayF (i : Nat) : Int × Int :=
  let q := rayF (arepF i)
  if q.1<0 then (-q.1,-q.2) else q

def orderCheckF (i : Nat) :=
  let a := positiveRayF i
  let b := positiveRayF (i+1)
  decide (0<a.1 ∧ 0<b.1 ∧ a.2*b.1<b.2*a.1)

theorem orderCheckF_eq : orderCheckF = numericOrderCheck := by
  funext i
  simp only [orderCheckF, positiveRayF, numericOrderCheck, positiveRay, fixedRepresentative, rayF_eq,
    arepF_eq]
  rfl

def sourceF (i : Nat) : Int × Int :=
  let f := i/3
  let k := i%3
  let p := originalInt (labelF f k)
  let q := originalInt (labelF f ((k+1)%3))
  (p.1-q.1,p.2-q.2)

def deltaCheckF (i : Nat) := deltaF i == sourceF i

theorem deltaCheckF_eq : deltaCheckF = deltaCheck := by
  funext i; simp only [deltaCheckF, sourceF, deltaCheck, sourceDelta, deltaF_eq, labelF_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
