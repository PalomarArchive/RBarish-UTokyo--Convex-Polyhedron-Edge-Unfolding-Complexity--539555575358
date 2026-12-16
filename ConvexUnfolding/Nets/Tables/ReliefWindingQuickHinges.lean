module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseChordData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Identical affine pieces along a chart hinge

Equal slope and potential codes on a single chart give the hinge identity
symbolically. A checked bit table detects the possible initial vertices of
the sparse residual corrections.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def hingeChordStarts : Array Nat := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2105344,131329,0,4194305,0,0,0,0,268451840,0,1048640,0,2048,0,0,0,0,0,0,0,0,2101248,268435456,0,0,524288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16777216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,516,33554432,0,8388608,32,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,516,33554432,0,8388608,2147516416,262146,2148532224,33686528,128,0,0,0,0,0,0,0,0,0,0,0,0,1056768,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1073741824,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2147549184,0,32832,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,2097216,402653184,0,0,5242880,8388624,2,32768,0,0,0,0,0,0,0,0,0,0,0,0,0,2097152,16,1050624,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8388608,538968064,0,0,0,0,0,0,0,67110912,0,3,0,0,0,0,0,0,0,0,0,0,16416,2097152,0,0,2147549184,0,96,0,0,0,0,0,0,0,0,0,0,4224,0,0,0,603979776,67117056,0,4096,262224,8]

def possibleHingeStart (v : Nat) := packed hingeChordStarts 1 v

private theorem starts_cover : (List.range 29).all (fun i =>
    (positive i).all fun e => possibleHingeStart e.1==1)=true := by decide +kernel

private theorem no_chord (a b : Nat) (ha : possibleHingeStart a=0) : positiveIndex a b=none := by
  apply List.find?_eq_none.mpr
  intro t ht hp
  have hm := of_decide_eq_true hp
  have one := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp starts_cover t ht) (a,b) hm)
  change possibleHingeStart a=1 at one
  omega

private theorem flat_change (v p : Q2) : change v v p=tripleZero := by
  have hdet : det2 v v=0 := by unfold det2; rw [Rat.mul_comm v.1 v.2,Rat.sub_self]
  unfold change tripleZero
  rw [hdet]
  simp [sub2,add2,scale2,show (0/2:Rat)=0 by decide +kernel,Rat.sub_self,Rat.add_zero]

private theorem flat_sum (v : Rat × Q2) : addTriple (subTriple v v) tripleZero=tripleZero := by
  simp [addTriple,subTriple,tripleZero,add2,sub2,Rat.sub_self,Rat.add_zero]

def flatHingeTest (j f g : Nat) : Bool :=
  let s := 1797*j+f
  let t := 1797*j+g
  decide (possibleHingeStart s=0 ∧ possibleHingeStart t=0 ∧
    packed slopeCode 7 s=packed slopeCode 7 t ∧ packed potentialCode 7 s=packed potentialCode 7 t)

private theorem flat_checked (j f g a b : Nat) (hc : flatHingeTest j f g=true) :
    localCheck j f j g a b=true := by
  have ⟨hs,ht,hg,hp⟩ := of_decide_eq_true hc
  have h₁ := no_chord (1797*j+f) (1797*j+g) hs
  have h₂ := no_chord (1797*j+g) (1797*j+f) ht
  simp only [localCheck,h₁,h₂,Option.isNone_none,Bool.true_or,and_self,decide_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro k hk
  have hg' : slope j f k=slope j g k := by unfold slope; rw [hg]
  have hp' : potential j f k=potential j g k := by unfold potential; rw [hp]
  simp [correction,h₁,h₂,hg',hp',flat_change,flat_sum]

def quickEdge (x j : Nat) : Bool :=
  let t := I0 x
  let e := E0 x
  if isPortB e then true else
  if t.1<561 ∧ t.2<561 then if j=6 then flatHingeTest 6 t.1 t.2 || localCheck 6 t.1 6 t.2 e.1 e.2 else true
  else if 561≤t.1 ∧ 561≤t.2 then if j<6 then flatHingeTest j t.1 t.2 || localCheck j t.1 j t.2 e.1 e.2 else true
  else if e=rimEdge j ∧ j<6 then localCheck 6 t.1 j t.2 e.1 e.2 else true

theorem quickEdge_eq (x j : Nat) : quickEdge x j=placedEdge x j := by
  have local_eq (k f g a b : Nat) : (flatHingeTest k f g || localCheck k f k g a b)=localCheck k f k g a b := by
    cases h : flatHingeTest k f g
    · simp
    · rw [flat_checked k f g a b h]
      rfl
  simp only [quickEdge,placedEdge,local_eq]

end ConvexUnfolding.SectionK.ReliefPackets.Winding
