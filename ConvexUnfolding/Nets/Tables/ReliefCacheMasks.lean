module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Winding-index membership grouped by chart point and sheet pair
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache

def validTurnMasks : Array Nat := #[503439391,534773791,2088991,1966591,8191,31464991,31464991,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
def neededTurnMasks : Array Nat := #[503316511,503439391,505282591,503316991,503324191,534773791,503316511,503439391,122911,2088991,123391,130591,31580191,122911,505282591,2088991,1966111,1966591,1973791,33423391,1966111,503316991,123391,1966591,511,8191,31457791,511,503324191,130591,1973791,8191,7711,31464991,7711,534773791,31580191,33423391,31457791,31464991,31457311,31457311,503316511,122911,1966111,511,7711,31457311,31]
def validMask (p : Nat) := (FastTable.ag validTurnMasks (p)).getD 0
def neededMask (j k : Nat) := (FastTable.ag neededTurnMasks (7*j+k)).getD 0

def supportedPoint (p : Nat) : Bool := (List.range 29).all fun n =>
  !(validMask p).testBit n || (let t := turnSlot (29*p+n)
    decide (t<turnCount ∧ turnPoint t=p ∧ turnId t=n))

theorem needed_mask (j k n : Nat) (hj : j<7) (hk : k<7) (hn : n∈termsOn j k) :
    (neededMask j k).testBit n=true := by
  have hs : (List.range 7).all (fun a => (List.range 7).all fun b =>
      (termsOn a b).all fun i => (neededMask a b).testBit i)=true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hs j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)) n hn

set_option maxRecDepth 12000 in
private theorem points0 : (List.range' 0 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points11 : (List.range' 11 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points22 : (List.range' 22 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points33 : (List.range' 33 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points44 : (List.range' 44 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points55 : (List.range' 55 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points66 : (List.range' 66 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points77 : (List.range' 77 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points88 : (List.range' 88 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points99 : (List.range' 99 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points110 : (List.range' 110 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points121 : (List.range' 121 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points132 : (List.range' 132 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points143 : (List.range' 143 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points154 : (List.range' 154 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points165 : (List.range' 165 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points176 : (List.range' 176 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points187 : (List.range' 187 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points198 : (List.range' 198 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points209 : (List.range' 209 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points220 : (List.range' 220 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points231 : (List.range' 231 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points242 : (List.range' 242 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points253 : (List.range' 253 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points264 : (List.range' 264 11).all supportedPoint=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem points275 : (List.range' 275 11).all supportedPoint=true := by decide +kernel

theorem point_mask (p : Nat) (hp : p<pointCount) : supportedPoint p=true := by
  change p<286 at hp
  by_cases h143 : p<143
  ·
    by_cases h66 : p<66
    ·
      by_cases h33 : p<33
      ·
        by_cases h11 : p<11
        ·
          exact List.all_eq_true.mp points0 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h22 : p<22
          ·
            exact List.all_eq_true.mp points11 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points22 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases h44 : p<44
        ·
          exact List.all_eq_true.mp points33 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h55 : p<55
          ·
            exact List.all_eq_true.mp points44 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points55 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases h99 : p<99
      ·
        by_cases h77 : p<77
        ·
          exact List.all_eq_true.mp points66 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h88 : p<88
          ·
            exact List.all_eq_true.mp points77 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points88 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases h121 : p<121
        ·
          by_cases h110 : p<110
          ·
            exact List.all_eq_true.mp points99 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points110 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h132 : p<132
          ·
            exact List.all_eq_true.mp points121 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points132 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases h209 : p<209
    ·
      by_cases h176 : p<176
      ·
        by_cases h154 : p<154
        ·
          exact List.all_eq_true.mp points143 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h165 : p<165
          ·
            exact List.all_eq_true.mp points154 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points165 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases h187 : p<187
        ·
          exact List.all_eq_true.mp points176 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h198 : p<198
          ·
            exact List.all_eq_true.mp points187 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points198 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases h242 : p<242
      ·
        by_cases h220 : p<220
        ·
          exact List.all_eq_true.mp points209 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h231 : p<231
          ·
            exact List.all_eq_true.mp points220 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points231 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases h264 : p<264
        ·
          by_cases h253 : p<253
          ·
            exact List.all_eq_true.mp points242 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points253 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases h275 : p<275
          ·
            exact List.all_eq_true.mp points264 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp points275 p (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

def maskSlots (i : Nat) : Bool :=
  let a := slotA i
  let b := slotB i
  let e := slotE i
  let j := sheetOf (entryA i)
  let k := sheetOf (entryB i)
  let r := facePoint a
  let m := neededMask j k
  decide (a<faceCount ∧ b<faceCount ∧ e<axisCount ∧ faceCorner a=entryA i ∧ faceRoot a=entryC i ∧
    faceCorner b=entryB i ∧ faceRoot b=0 ∧ facePoint a=facePoint b ∧ angleCorner e=entryE i) &&
  decide (j<7 ∧ k<7 ∧ r<pointCount ∧ m &&& validMask r=m)

theorem slots_append (a m n : Nat)
    (left : (List.range' a m).all maskSlots=true)
    (right : (List.range' (a+m) n).all maskSlots=true) :
    (List.range' a (m+n)).all maskSlots=true := by
  rw [←List.range'_append_1,List.all_append,left,right]
  rfl

theorem slots_of_mask (i : Nat) (h : maskSlots i=true) : checkSlots i=true := by
  have h := Bool.and_eq_true_iff.mp h
  obtain ⟨hj,hk,hr,hm⟩ := of_decide_eq_true h.2
  apply Bool.and_eq_true_iff.mpr
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro n hn
  have hn' := needed_mask _ _ _ hj hk hn
  have hm' := congrArg (fun m : Nat => m.testBit n) hm
  rw [Nat.testBit_and,hn'] at hm'
  have bit : (validMask (facePoint (slotA i))).testBit n=true := by simpa using hm'
  have bound : n<29 := List.mem_range.mp (List.mem_filter.mp hn).1
  have ok := List.all_eq_true.mp (point_mask _ hr) n (List.mem_range.mpr bound)
  simp only [bit,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  apply decide_eq_true
  exact ok

#print axioms slots_of_mask
end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
