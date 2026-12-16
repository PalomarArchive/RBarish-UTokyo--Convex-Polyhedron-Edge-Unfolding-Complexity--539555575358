module
public import ConvexUnfolding.Nets.Tables.ReliefEntryKey

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transfer from the distinct integer rows in a finite block of contacts
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

def primaryIndex (word offset : Nat) : Nat := (word >>> (6*offset)) % 64

def indexedKeys (base width word : Nat) (anchors : Array Nat) : Bool :=
  (List.range width).all fun offset =>
    let k := primaryIndex word offset
    let j := anchors[k]?.getD 0
    decide (k<anchors.size) &&
      (decide (offset=j) || decide (arithmeticKey (base+offset)=arithmeticKey (base+j)))

theorem indexed_gap (base width word : Nat) (anchors : Array Nat)
    (cover : indexedKeys base width word anchors=true)
    (paid : ∀ k, k<anchors.size → CachedGap (base+(anchors[k]?.getD 0)))
    (i : Nat) (lo : base≤i) (hi : i<base+width) : CachedGap i := by
  let off := i-base
  have inside : off<width := by dsimp [off]; omega
  have eqn : i=base+off := by dsimp [off]; omega
  have ck := List.all_eq_true.mp cover off (List.mem_range.mpr inside)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ck
  obtain ⟨hk,same⟩ := ck
  rw [eqn]
  rcases same with hj|hk'
  · rw [hj]; exact paid _ hk
  · exact cached_gap_of_same _ _ hk' (paid _ hk)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.indexed_gap
