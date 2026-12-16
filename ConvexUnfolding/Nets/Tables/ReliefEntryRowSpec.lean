module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefFastVelocity
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Contact coverage through checked vector, angle and sheet indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open RecordCache

def sheetPair (a b : Nat) : Nat × Nat :=
  if a=6 then (b,b) else if b=6 then (a,a) else if a≤b then (a,b) else (b,a)

private theorem sheet_terms (a b : Nat) : termsOn a b=termsOn (sheetPair a b).1 (sheetPair a b).2 := by
  unfold sheetPair
  split
  · rename_i ha
    simp [ha,termsOn,or_comm,or_left_comm]
  · split
    · rename_i hb
      simp [hb,termsOn,or_comm,or_left_comm]
    · split
      · rfl
      · simp [termsOn,or_comm,or_left_comm]

end ConvexUnfolding.SectionK.ReliefPackets.Winding
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap RecordCache

structure RowSpec where
  axis : Nat
  va : Nat
  vb : Nat
  point : Nat
  sheetA : Nat
  sheetB : Nat
deriving Inhabited, DecidableEq

def actualSpec (i : Nat) : RowSpec :=
  let sk := sheetPair (sheetOf (entryA i)) (sheetOf (entryB i))
  ⟨angleId (slotE i),faceVector (slotA i),faceVector (slotB i),facePoint (slotA i),sk.1,sk.2⟩

def fixedTerms : Array (Array (List Nat)) := #[
  #[[0,1,2,3,4,25,26,27,28],[0,1,2,3,4,13,14,15,16,25,26,27,28],[0,1,2,3,4,17,18,19,20,25,26,27,28],[0,1,2,3,4,5,6,7,8,25,26,27,28],[0,1,2,3,4,9,10,11,12,25,26,27,28],[0,1,2,3,4,21,22,23,24,25,26,27,28],[0,1,2,3,4,25,26,27,28]],
  #[[0,1,2,3,4,13,14,15,16,25,26,27,28],[0,1,2,3,4,13,14,15,16],[0,1,2,3,4,13,14,15,16,17,18,19,20],[0,1,2,3,4,5,6,7,8,13,14,15,16],[0,1,2,3,4,9,10,11,12,13,14,15,16],[0,1,2,3,4,13,14,15,16,21,22,23,24],[0,1,2,3,4,13,14,15,16]],
  #[[0,1,2,3,4,17,18,19,20,25,26,27,28],[0,1,2,3,4,13,14,15,16,17,18,19,20],[0,1,2,3,4,17,18,19,20],[0,1,2,3,4,5,6,7,8,17,18,19,20],[0,1,2,3,4,9,10,11,12,17,18,19,20],[0,1,2,3,4,17,18,19,20,21,22,23,24],[0,1,2,3,4,17,18,19,20]],
  #[[0,1,2,3,4,5,6,7,8,25,26,27,28],[0,1,2,3,4,5,6,7,8,13,14,15,16],[0,1,2,3,4,5,6,7,8,17,18,19,20],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,21,22,23,24],[0,1,2,3,4,5,6,7,8]],
  #[[0,1,2,3,4,9,10,11,12,25,26,27,28],[0,1,2,3,4,9,10,11,12,13,14,15,16],[0,1,2,3,4,9,10,11,12,17,18,19,20],[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,9,10,11,12],[0,1,2,3,4,9,10,11,12,21,22,23,24],[0,1,2,3,4,9,10,11,12]],
  #[[0,1,2,3,4,21,22,23,24,25,26,27,28],[0,1,2,3,4,13,14,15,16,21,22,23,24],[0,1,2,3,4,17,18,19,20,21,22,23,24],[0,1,2,3,4,5,6,7,8,21,22,23,24],[0,1,2,3,4,9,10,11,12,21,22,23,24],[0,1,2,3,4,21,22,23,24],[0,1,2,3,4,21,22,23,24]],
  #[[0,1,2,3,4,25,26,27,28],[0,1,2,3,4,13,14,15,16],[0,1,2,3,4,17,18,19,20],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,9,10,11,12],[0,1,2,3,4,21,22,23,24],[0,1,2,3,4]]]

def fastTerms (a b : Nat) := if a<7 ∧ b<7 then ((fixedTerms[a]?.getD #[])[b]?.getD []) else termsOn a b

private theorem fixed_terms_checked : (List.range 7).all (fun a => (List.range 7).all (fun b =>
    decide (((fixedTerms[a]?.getD #[])[b]?.getD [])=termsOn a b)))=true := by decide +kernel

theorem fast_terms_eq (a b : Nat) : fastTerms a b=termsOn a b := by
  unfold fastTerms
  split
  · rename_i inside
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp fixed_terms_checked a (List.mem_range.mpr inside.1)) b (List.mem_range.mpr inside.2))
  · rfl

def specRow (s : RowSpec) : Nat × Pair × List Generator :=
  let axis := (angleX s.axis,angleY s.axis)
  (angleDen s.axis*G,projectZ axis (minusZ (RecordCache.fastVelocityZ s.va) (RecordCache.fastVelocityZ s.vb)),
   columnsZ (fastTerms s.sheetA s.sheetB)
    (fun n => projectZ axis (RecordCache.fastVelocityZ (turnVector (turnSlot (29*s.point+n))))))

theorem spec_row (i : Nat) : specRow (actualSpec i)=entryRow i := by
  unfold specRow actualSpec entryRow angleZ angleH entryIds entryTurn entryTurnSlot
  simp only [RecordCache.fastVelocityZ_eq]
  rw [fast_terms_eq,←sheet_terms (sheetOf (entryA i)) (sheetOf (entryB i))]

def rowDistance (s : RowSpec) (pivot n : Nat) :=
  let row := specRow s
  Modular.distancePass pivot (n:Int) row.2.2 row.2.1 ((row.1/2^900:Nat):Int)
end ConvexUnfolding.SectionK.ReliefPackets.Winding

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.SpecTable
open ConvexUnfolding.SectionK.WindingGap EntryTable RecordCache

def shape (s : RowSpec) := (s.axis,s.point,s.sheetA,s.sheetB)

def facts (s : RowSpec) (pivot n : Nat) : Pair :=
  let gs := (specRow s).2.2
  let m := mag (gs[pivot]?.getD default).slope
  (m,Modular.band (n:Int) m gs)

theorem facts_of_shape (s z : RowSpec) (pivot n : Nat) (h : shape s=shape z) :
    facts s pivot n=facts z pivot n := by
  simp only [shape,Prod.mk.injEq] at h
  obtain ⟨ha,hp,hj,hk⟩ := h
  unfold facts specRow
  rw [ha,hp,hj,hk]

def baseCheck (s : RowSpec) (n : Nat) (b : Pair) : Bool :=
  let row := specRow s
  let p := row.2.1
  let a := mag (Modular.rem (n*p.1) b.1)
  let w := b.2+mag (n*p.2)+n*((row.1/2^900:Nat):Int)
  decide (0<(n:Int) ∧ 0<b.1 ∧ w<a ∧ a+w<b.1)

def bandOK (specs : Array RowSpec) (b : Band) : Bool :=
  decide (facts (specs[b.anchor]?.getD default) b.pivot b.n=b.values)

def methodOK (s : RowSpec) (specs : Array RowSpec) (bands : Array Band) : Method → Bool
  | .distance p n => rowDistance s p n
  | .band k =>
    let b := bands[k]?.getD default
    decide (k<bands.size ∧ shape s=shape (specs[b.anchor]?.getD default)) && baseCheck s b.n b.values
  | .modular hs =>
    let row := specRow s
    Modular.quickVerify hs row.2.2 row.2.1 ((row.1/2^900:Nat):Int)
  | .lattice axes order pivot =>
    let row := specRow s
    Lattice.checkWith Lattice.fastRangeCheck (orderedAxes axes order) pivot row.2.2 row.2.1
      ((row.1/2^900:Nat):Int)

theorem method_pays (i : Nat) (s : RowSpec) (eqv : actualSpec i=s) (specs : Array RowSpec)
    (bands : Array Band) (hB : ∀ j, j<bands.size → bandOK specs (bands[j]?.getD default)=true)
    (m : Method) (pass : methodOK s specs bands m=true) : CachedGap i := by
  have row : specRow s=entryRow i := eqv ▸ spec_row i
  cases m with
  | distance p n =>
    apply cached_distance_gap i p n
    unfold methodOK rowDistance at pass
    rwa [row] at pass
  | modular hs =>
    apply cached_quick_gap i hs
    unfold methodOK at pass
    rwa [row] at pass
  | lattice axes order pivot =>
    apply cached_pruned_gap i axes order pivot
    unfold methodOK at pass
    rwa [row] at pass
  | band k =>
    let b := bands[k]?.getD default
    simp only [methodOK,Bool.and_eq_true,decide_eq_true_eq] at pass
    have support := facts_of_shape s (specs[b.anchor]?.getD default) b.pivot b.n pass.1.2
    have hval : facts (specs[b.anchor]?.getD default) b.pivot b.n=b.values :=
      of_decide_eq_true (hB k pass.1.1)
    have baseOK := pass.2
    unfold baseCheck at baseOK
    apply cached_gap_of_distance_facts i b.pivot b.n b.values
    · have z := support.trans hval
      unfold facts at z
      rwa [row] at z
    · rwa [row] at baseOK

def matchRows (base width word : Nat) (specs : Array RowSpec) : Bool :=
  (List.range width).all fun j =>
    let k := primaryIndex word j
    decide (k<specs.size ∧ actualSpec (base+j)=specs[k]?.getD default)

def allOK (specs : Array RowSpec) (plans : Array Method) (bands : Array Band) : Bool :=
  (List.range bands.size).all (fun k => bandOK specs (bands[k]?.getD default)) &&
  (List.range specs.size).all (fun k => methodOK (specs[k]?.getD default) specs bands (plans[k]?.getD default))

theorem allOK_of_ranges (specs : Array RowSpec) (plans : Array Method) (bands : Array Band)
    (h₁ : (List.range' 0 bands.size).all
      (fun k => bandOK specs ((FastTable.ag bands k).getD default))=true)
    (h₂ : (List.range' 0 specs.size).all
      (fun k => methodOK ((FastTable.ag specs k).getD default) specs bands
        ((FastTable.ag plans k).getD default))=true) :
    allOK specs plans bands=true := by
  simp only [FastTable.ag_array] at h₁ h₂
  unfold allOK
  rw [List.range_eq_range', List.range_eq_range', h₁, h₂]
  rfl

theorem block_sound (base width word : Nat) (specs : Array RowSpec) (plans : Array Method) (bands : Array Band)
    (hk : matchRows base width word specs=true) (hp : allOK specs plans bands=true)
    (i : Nat) (lo : base≤i) (hi : i<base+width) : CachedGap i := by
  let j := i-base
  have hj : j<width := by dsimp [j]; omega
  let k := primaryIndex word j
  have eh : base+j=i := by dsimp [j]; omega
  have ck := List.all_eq_true.mp hk j (List.mem_range.mpr hj)
  have key : k<specs.size ∧ actualSpec (base+j)=specs[k]?.getD default := of_decide_eq_true ck
  rw [eh] at key
  simp only [allOK,Bool.and_eq_true] at hp
  exact method_pays i (specs[k]?.getD default) key.2 specs bands
    (fun j hj => List.all_eq_true.mp hp.1 j (List.mem_range.mpr hj))
    (plans[k]?.getD default) (List.all_eq_true.mp hp.2 k (List.mem_range.mpr key.1))
end ConvexUnfolding.SectionK.ReliefPackets.Winding.SpecTable
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.SpecTable.block_sound
