module
public import ConvexUnfolding.Nets.Tables.ReliefModularGap
public import ConvexUnfolding.Nets.Tables.ReliefContactEquivalent

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Certified modular checks on actual representative contact records
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionC.DyadicBounds

def entryPass (i : Nat) (hints : List Modular.Hint) : Bool :=
  let row := contactRecord (entryA i) (entryB i) (entryE i) (entryC i)
  Modular.verify hints row.2.2 row.2.1 ((row.1/2^900:Nat):Int)

theorem entry_gap_of_pass (i : Nat) (hints : List Modular.Hint) (pass : entryPass i hints=true)
    (k : Nat → Int) (T : Nat) (hT : 1≤T)
    (hk : ∀ n∈termsOn (sheetOf (entryA i)) (sheetOf (entryB i)),
      -((turnBound[n]?.getD 0:Nat):Int)≤k n ∧ k n≤((turnBound[n]?.getD 0:Nat):Int)) :
    let v := contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) k
    let e := radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat) := by
  apply numberRecord_gap_of_separated _ _ _ _ _ _ _ _ k T hT hk
  intro row r h
  exact Modular.verify_sound hints row.2.2 row.2.1 r ((row.1/2^900:Nat):Int) (T:Int) (Int.natCast_nonneg _) (by exact_mod_cast hT) h pass

def EntryGap (i : Nat) : Prop :=
  ∀ (k : Nat → Int) (T : Nat), 1≤T →
    (∀ n∈termsOn (sheetOf (entryA i)) (sheetOf (entryB i)),
      -((turnBound[n]?.getD 0:Nat):Int)≤k n ∧ k n≤((turnBound[n]?.getD 0:Nat):Int)) →
    let v := contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) k
    let e := radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat)

def batchPass (lo n : Nat) (plans : Array (List Modular.Hint)) : Bool :=
  (List.range' lo n).all fun i => entryPass i (plans[i-lo]?.getD [])

theorem entry_gap_of_batch (lo n : Nat) (plans : Array (List Modular.Hint)) (pass : batchPass lo n plans=true)
    (i : Nat) (lower : lo≤i) (upper : i<lo+n) : EntryGap i :=
  entry_gap_of_pass i _ (List.all_eq_true.mp pass i (List.mem_range'_1.mpr ⟨lower,upper⟩))

#print axioms entry_gap_of_batch
end ConvexUnfolding.SectionK.ReliefPackets.Winding
