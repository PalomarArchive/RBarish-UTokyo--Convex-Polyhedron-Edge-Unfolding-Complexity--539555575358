module
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Each nonzero tiny-profile vertex has only one slot at its atlas rank
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
open ConvexUnfolding.SectionK.ExteriorAtlas

def supported (w : Nat) : Prop := 149≤w ∧ w<285 ∨ 289≤w
instance (w : Nat) : Decidable (supported w) := inferInstanceAs (Decidable (149≤w ∧ w<285 ∨ 289≤w))

def code (j w : Nat) := if supported w then 1+901*j+w else 0

def rankProfile (k : Nat) : Bool :=
  let i := rankAt (k/901) (k%901)
  decide (4004≤i) || code (k/901) (k%901)==code (representative i/901) (representative i%901)

private def rankChunk (j : Nat) : Bool := (List.range' (901*j) 901).all rankProfile

set_option maxRecDepth 10000 in
private theorem rank0 : rankChunk 0=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem rank1 : rankChunk 1=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem rank2 : rankChunk 2=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem rank3 : rankChunk 3=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem rank4 : rankChunk 4=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem rank5 : rankChunk 5=true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem rank6 : rankChunk 6=true := by decide +kernel

theorem rank_code (j w : Nat) (hj : j<7) (hw : w<901) (hr : rankAt j w<4004) :
    code j w=code (representative (rankAt j w)/901) (representative (rankAt j w)%901) := by
  have hc : rankChunk j=true := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rank0
    · exact rank1
    · exact rank2
    · exact rank3
    · exact rank4
    · exact rank5
    · exact rank6
  have hh := List.all_eq_true.mp hc (901*j+w) (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  have hd : (901*j+w)/901=j := by omega
  have hm : (901*j+w)%901=w := by omega
  simpa only [rankProfile,hd,hm,show ¬(rankAt j w>=4004) by omega,
    decide_false,Bool.false_or,beq_iff_eq] using hh

end ConvexUnfolding.SectionK.ReliefPackets.Tiny
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Tiny.rank_code
