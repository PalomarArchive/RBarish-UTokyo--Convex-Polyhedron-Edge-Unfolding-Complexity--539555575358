module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntries
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Unique decoding of the fixed mixed-radix key for a contact representative
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem modelCode_lt (a : Nat) (ha : sheetOf a<7) : modelCode a<131072 := by
  have h1 : packed potentialCode 7 (a/3)<128 := Nat.mod_lt _ (by decide)
  have h2 : packed slopeCode 7 (a/3)<128 := Nat.mod_lt _ (by decide)
  unfold modelCode
  omega

private theorem modelCode_fields (a b : Nat) (he : modelCode a=modelCode b) :
    sheetOf a=sheetOf b ∧ packed potentialCode 7 (a/3)=packed potentialCode 7 (b/3) ∧
    packed slopeCode 7 (a/3)=packed slopeCode 7 (b/3) := by
  have p (v : Nat) : packed potentialCode 7 (v/3)<128 := Nat.mod_lt _ (by decide)
  have s (v : Nat) : packed slopeCode 7 (v/3)<128 := Nat.mod_lt _ (by decide)
  have := p a; have := p b; have := s a; have := s b
  unfold modelCode at he
  omega

theorem candidateKey_equivalent (a b e c i : Nat) (hi : i<caseCount) (hc : c<4) (hC : entryC i<4)
    (ha : sheetOf a<7) (hb : sheetOf b<7) (hA : sheetOf (entryA i)<7) (hB : sheetOf (entryB i)<7)
    (h : candidateKey a b e c=candidateKey (entryA i) (entryB i) (entryE i) (entryC i)) :
    equivalent a b e c i=true := by
  have hmA := modelCode_lt a ha; have hmB := modelCode_lt b hb
  have hnA := modelCode_lt (entryA i) hA; have hnB := modelCode_lt (entryB i) hB
  have di (v : Nat) : dirOf v<65536 := Nat.mod_lt _ (by decide)
  have d1 := di e; have d2 := di (entryE i)
  unfold candidateKey at h
  have four {u v x y : Nat} (hx : x<4) (hy : y<4) (he : u*4+x=v*4+y) : u=v ∧ x=y := by omega
  have big {u v x y : Nat} (hx : x<131072) (hy : y<131072) (he : u*131072+x=v*131072+y) : u=v ∧ x=y := by omega
  obtain ⟨h3,ec⟩ := four hc hC h
  obtain ⟨h2,mB⟩ := big hmB hnB h3
  obtain ⟨h1,mA⟩ := big hmA hnA h2
  have er : rankOf a=rankOf (entryA i) := by omega
  have ed : dirOf e=dirOf (entryE i) := by omega
  simp only [equivalent,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hi,ec,er,ed⟩,modelCode_fields a _ mA⟩,modelCode_fields b _ mB⟩

end ConvexUnfolding.SectionK.ReliefPackets.Winding
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.candidateKey_equivalent
