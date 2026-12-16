module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSupport
public import ConvexUnfolding.Nets.Tables.ReliefCoarseCompression
public import ConvexUnfolding.Nets.Tables.ReliefPacketRootGrid

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rational contact records and their integer denominator normalization
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.WindingGap (Generator)

abbrev Coeff := Rat × Rat
def rootId (c : Nat) := if c=0 then 140 else if c=1 then 281 else 286

def rootField (c b : Nat) : Rat × Q2 :=
  let ph := if b=0 then refPhase fpPt c else tripleZero
  let r := rootId c
  (ph.1,sub2 ph.2 (HGT.strain (slope 6 r b) (placedPoint 6 c)))

def atPoint (j f c b : Nat) (w : Q2) :=
  let p := addTriple (subTriple (rootField c b) (potential 6 (rootId c) b)) (potential j f b)
  rigidAt (slope j f b) p w

def projected (h : Nat → Rat) : Coeff :=
  let term := fun i => h (i+1)*baselineFactor i*nu/baselineLambda i
  (h 0+term 0*(baselineLoad 0:Rat)+term 1*(baselineLoad 1:Rat)+term 2*(baselineLoad 2:Rat),
    term 0/64+term 1/64+term 2/64)

def baseProjection (j f c l g d : Nat) (p axis : Q2) : Coeff :=
  projected fun b => det2 axis (sub2 (atPoint j f c b p) (atPoint l g d b p))

def generatorProjection (i : Nat) (p axis : Q2) : Coeff :=
  projected fun b =>
    let a := generator i b
    det2 axis (HGT.killing a.1 a.2 p)

def normalization (d : Q2) : Rat :=
  let m := max d.1.abs d.2.abs
  if d.1<0 ∨ d.1=0 ∧ d.2≤0 then m else -m

def normalized (d : Q2) : Q2 := scale2 (1/normalization d) d

def lcmPair (p : Coeff) := Nat.lcm p.1.den p.2.den

def integerize (D : Nat) (q : Rat) : Int := q.num*((D/q.den:Nat):Int)

def iPair (D : Nat) (p : Coeff) : Int × Int := (integerize D p.1,integerize D p.2)

def termsOn (j k : Nat) := (List.range 29).filter fun i =>
  let s := (FastTable.ag turnSheet (i)).getD 7
  s=6 ∨ s=j ∨ s=k

def recordScale (p : Coeff) (gs : List (Nat × Coeff)) :=
  gs.foldl (fun a g => Nat.lcm a (lcmPair g.2)) (lcmPair p)

def numberRecord (j f c l g d : Nat) (pt dir : Q2) : Nat × (Int × Int) × List Generator :=
  let p := baseProjection j f c l g d pt dir
  let gs := (termsOn j l).map fun i => (i,generatorProjection i pt dir)
  let D := recordScale p gs
  (D,iPair D p,gs.map fun h =>
    let z := iPair D h.2
    ⟨z.1,z.2,(FastTable.ag turnBound (h.1)).getD 0⟩)

def passes (j f c l g d : Nat) (pt dir : Q2) : Bool :=
  let record := numberRecord j f c l g d pt dir
  WindingGap.compressedCheck record.2.2 record.2.1 ((record.1/2^900:Nat):Int)

#print axioms numberRecord
end ConvexUnfolding.SectionK.ReliefPackets.Winding
