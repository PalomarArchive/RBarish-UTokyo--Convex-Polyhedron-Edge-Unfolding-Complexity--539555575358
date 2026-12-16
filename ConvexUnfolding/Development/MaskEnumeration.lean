module

public import ConvexUnfolding.Input.EdgeBits
public import ConvexUnfolding.Nets.Strong.StrongVerifier
public import ConvexUnfolding.Nets.Registered.MapWith
public import ConvexUnfolding.Nets.Assembly.SourceShape

/-! Deterministic enumeration of all genuine-edge masks, with registered word transducers
for reading the width, growing the mask table, and counting accepting rows in binary. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained.MaskEnumeration

open Complexity
open SectionE.RegisteredPairMaps SectionF.RegisteredSelection
open SectionF.RegisteredListFold SectionF.RegisteredIteration
open SectionH.Reduction.SourceShape (catW catW_spec catW_polyTime)
open SectionG SectionI.Reg SectionI.Strong CountingBridge

def masks : Nat → List Word
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

theorem masks_length (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

theorem mask_length {w : Word} {n : Nat} (h : w ∈ masks n) : w.length = n := by
  induction n generalizing w with
  | zero => simpa [masks] using h
  | succ n ih =>
    simp only [masks, List.mem_append, List.mem_map] at h
    rcases h with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;> simp [ih ha]

theorem tableSum (n : Nat) (f : Word → Nat) :
    ((masks n).map f).sum = sumWords n f := by
  induction n generalizing f with
  | zero => simp [masks, sumWords]
  | succ n ih => simp [masks, sumWords, List.map_map, Function.comp_def, ih]

theorem enc_append (xs ys : List Word) :
    encodeList (xs ++ ys) = encodeList xs ++ encodeList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList, pairWords, ih, List.append_assoc]

theorem table_size (n : Nat) : (encodeList (masks n)).length = (2*n+1)*2^n := by
  have h : ∀ xs : List Word, (∀ x ∈ xs, x.length = n) →
      (encodeList xs).length = (2*n+1)*xs.length := by
    intro xs
    induction xs with
    | nil => simp [encodeList]
    | cons x xs ih =>
      intro hall
      simp only [encodeList, Complexity.pairWords_length, List.length_cons, Nat.mul_succ]
      rw [ih (fun a ha => hall a (by simp [ha])), hall x (by simp)]
      omega
  rw [h _ (fun _ hx => mask_length hx), masks_length]

def side (b : Bool) : Word → Word :=
  fun w => mapWith (catW (constWord [b]) secondWord) (pairWords [] w)

theorem side_reg (b : Bool) : PolyTime (side b) :=
  polyTime_comp (g:=mapWith _) (mapWith_polyTime _ (catW_polyTime _ _ (constWord_polyTime _)
    secondWord_polyTime)) (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

theorem side_spec (b : Bool) (xs : List Word) :
    side b (encodeList xs) = encodeList (xs.map (b :: ·)) := by
  simp [side, mapWith_spec, catW_spec, constWord]

def grow : Word → Word := pairWith firstWord (fun w => catW (side false) (side true) (secondWord w))

theorem grow_reg : PolyTime grow :=
  pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=catW _ _)
    (catW_polyTime _ _ (side_reg false) (side_reg true)) secondWord_polyTime)

theorem grow_iter (bits : Word) (n : Nat) :
    iter grow n (pairWords bits (encodeList [[]])) = pairWords bits (encodeList (masks n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ_outer, ih]
    simp [grow, masks, pairWith, catW_spec, side_spec, enc_append]

def width : Word → Word :=
  condWord MeshCheck.parseOkW EdgeIntegration.edgeCtrW (constWord [])

theorem width_reg : PolyTime width := condWord_polyTime _ _ _ MeshCheck.parseOkW_polyTime
  EdgeIntegration.edgeCtrW_polyTime (constWord_polyTime [])

theorem width_parsed {bits M} (h : BinaryTarget.parseMesh bits = some M) :
    (width bits).length = M.edges.length := by
  rw [width, condWord_spec, MeshCheck.hparse_discharged, h]
  simp only [Option.isSome_some, ite_true]
  exact EdgeIntegration.hedge_discharged bits M h

theorem width_bad {bits} (h : BinaryTarget.parseMesh bits = none) : width bits = [] := by
  rw [width, condWord_spec, MeshCheck.hparse_discharged, h]
  rfl

theorem width_linear (bits : Word) : (width bits).length ≤ 3*bits.length := by
  cases h : BinaryTarget.parseMesh bits with
  | none => simp [width_bad h]
  | some M => rw [width_parsed h]; exact BinaryTarget.parseMesh_edge_bound bits M h

theorem width_budget (bits : Word) :
    (width bits).length ≤ 12*bits.length / (bits.length.log2+1) := by
  cases h : BinaryTarget.parseMesh bits with
  | none => simp [width_bad h]
  | some M => rw [width_parsed h]; exact parsed_edge_budget h

def setup : Word → Word := pairWith (pairWith id (constWord (encodeList [[]]))) width

theorem setup_reg : PolyTime setup := pairWith_polyTime _ _
  (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _)) width_reg

def fillZeros (w : Word) : Word := shiftW (fun _ => false)
  (PaddedAssembly.dropBits (pairWords (PaddedAssembly.vTriple w) (secondWord w)))

theorem fillZeros_reg : PolyTime fillZeros :=
  polyTime_comp (g:=shiftW _) (shiftW_polyTime _) (polyTime_comp (g:=PaddedAssembly.dropBits)
    PaddedAssembly.dropBits_polyTime
    (pairWith_polyTime _ _ PaddedAssembly.vTriple_polyTime secondWord_polyTime))

theorem fillZeros_spec (bits mask : Word) :
    fillZeros (pairWords bits mask) = List.replicate (3*bits.length-mask.length) false := by
  simp [fillZeros, shiftW_spec, PaddedAssembly.dropBits_spec, PaddedAssembly.vTriple,
    List.map_const']
  congr 2
  omega

def leaf (V : Word → Word) : Word → Word :=
  fun w => V (pairWith firstWord (catW secondWord fillZeros) w)

theorem leaf_reg {V} (h : PolyTime V) : PolyTime (leaf V) :=
  polyTime_comp (g:=V) h (pairWith_polyTime _ _ firstWord_polyTime
    (catW_polyTime _ _ secondWord_polyTime fillZeros_reg))

theorem leaf_spec (V : Word → Word) (bits mask : Word) :
    leaf V (pairWords bits mask) = V (pairWords bits (padMask (3*bits.length) mask)) := by
  simp [leaf, pairWith, catW_spec, fillZeros_spec, padMask]

def tallyStep : Word → Word :=
  condWord secondWord (catW (constWord [true]) firstWord) firstWord

theorem tallyStep_spec (a x : Word) : tallyStep (pairWords a x) =
    (if x.headD false then true::a else a) := by
  simp [tallyStep, condWord_spec, catW_spec, constWord]

theorem tally_reg : PolyTime (foldWord tallyStep) := by
  apply foldWord_polyTime _ (condWord_polyTime _ _ _ secondWord_polyTime
    (catW_polyTime _ _ (constWord_polyTime _) firstWord_polyTime) firstWord_polyTime) 0 1
  intro a x
  change (tallyStep (pairWords a x)).length ≤ _
  rw [tallyStep_spec]
  split <;> simp

theorem tally_spec (a : Word) (xs : List Word) :
    (xs.foldl (fun a x => tallyStep (pairWords a x)) a).length =
    a.length + (xs.map (fun x => if x.headD false then 1 else 0)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, tallyStep_spec]
    split <;> simp_all <;> omega

def finish (V : Word → Word) : Word → Word :=
  fun w => HullIndexing.binOf (foldWord tallyStep (pairWords [] (mapWith (leaf V) w)))

theorem finish_reg {V} (h : PolyTime V) : PolyTime (finish V) :=
  polyTime_comp (g:=HullIndexing.binOf) HullIndexing.binOf_polyTime
    (polyTime_comp (g:=foldWord tallyStep) tally_reg
      (pairWith_polyTime _ _ (constWord_polyTime []) (mapWith_polyTime _ (leaf_reg h))))

theorem finish_spec (V : Word → Word) (bits : Word) (n : Nat) :
    TargetRuntime.BinaryArithmetic.value (finish V (pairWords bits (encodeList (masks n)))) =
    countWords n (fun w => (V (pairWords bits (padMask (3*bits.length) w))).headD false) := by
  simp [finish, HullIndexing.binOf_value, mapWith_spec, foldWord_spec, tally_spec,
    List.map_map, Function.comp_def, leaf_spec, tableSum, countWords]

def run (V : Word → Word) (bits : Word) : Word :=
  finish V (iter grow (width bits).length (pairWords bits (encodeList [[]])))

private theorem canonical_leaf {e T : Nat} (he : e ≤ T) (check : Word → Bool)
    {mask : Word} (hm : mask.length = e) :
    paddedCheck e T check (padMask T mask) = check mask := by
  simpa [padMask, hm] using paddedCheck_append e T he check mask
    (List.replicate (T-e) false) hm (by simp)

theorem weak_count (bits : Word) :
    TargetRuntime.BinaryArithmetic.value (run VerifierFinal.V bits) = BinaryTarget.count bits := by
  rw [run, grow_iter, finish_spec]
  cases hp : BinaryTarget.parseMesh bits with
  | none => simp only [width_bad hp, List.length_nil, countWords, sumWords, VerifierFinal.V_spec,
      BinaryTarget.acceptsPadded, BinaryTarget.count, hp, Bool.false_eq_true, ite_false]
  | some M =>
    simp only [width_parsed hp, BinaryTarget.count, hp, countWords]
    apply sumWords_congr
    intro w hw
    simp only [VerifierFinal.V_spec, BinaryTarget.acceptsPadded, hp,
      canonical_leaf (BinaryTarget.parseMesh_edge_bound bits M hp) _ hw]

theorem strong_count (bits : Word) :
    TargetRuntime.BinaryArithmetic.value (run StrongVerifier.VS bits) = StrongTarget.count bits := by
  rw [run, grow_iter, finish_spec]
  cases hp : BinaryTarget.parseMesh bits with
  | none => simp only [width_bad hp, List.length_nil, countWords, sumWords, StrongVerifier.VS_spec,
      StrongTarget.acceptsPadded, StrongTarget.count, hp, Bool.false_eq_true, ite_false]
  | some M =>
    simp only [width_parsed hp, StrongTarget.count, hp, countWords]
    apply sumWords_congr
    intro w hw
    simp only [StrongVerifier.VS_spec, StrongTarget.acceptsPadded, hp,
      canonical_leaf (BinaryTarget.parseMesh_edge_bound bits M hp) _ hw]

theorem weak_decision (bits : Word) :
    0 < TargetRuntime.BinaryArithmetic.value (run VerifierFinal.V bits) ↔ BinaryTarget.language bits := by
  rw [weak_count, BinaryTarget.count_positive_iff]

theorem strong_decision (bits : Word) :
    0 < TargetRuntime.BinaryArithmetic.value (run StrongVerifier.VS bits) ↔ StrongTarget.language bits := by
  rw [strong_count, StrongTarget.count_positive_iff]

end ConvexUnfolding.FineGrained.MaskEnumeration
