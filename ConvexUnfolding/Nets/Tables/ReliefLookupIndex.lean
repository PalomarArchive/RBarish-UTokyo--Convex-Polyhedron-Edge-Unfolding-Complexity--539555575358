module

public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefLookupTrees2Check

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corner index, stamp, tag and group checks through the literal word trees

Twins of the direction, representative, model, incidence position, word tag, group guess and
case entry lookups that read the literal trees of `ReliefLookupTrees2`, and twins of
`quickIndex`, `stampTest`, `quickTagTest` and `groupCheck` built from them and from the twins of
`ReliefLookupPair`. Every twin is proved equal to the original.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-! ## Flat tables -/

def dirF (i : Nat) := pk (FastTable.get 0 dirT) 16 i
def repF (i : Nat) := pk (FastTable.get 0 repT) 16 i
def arepF (i : Nat) := pk (FastTable.get 0 arepT) 16 i
def modelF (a : Nat) :=
  (sheetOf a*128+pk (FastTable.get 0 potT) 7 (a/3))*128+pk (FastTable.get 0 slT) 7 (a/3)

theorem dirF_eq : dirF = quickDir := by
  funext i; rw [quickDir_eq]; simp only [dirF, dirOf, pk, packed, get_flat _ _ dirT_eq]

theorem repF_eq : repF = dirRep := by
  funext i; simp only [repF, dirRep, pk, packed, get_flat _ _ repT_eq]

theorem arepF_eq : arepF = packed angleRepresentatives 16 := by
  funext i; simp only [arepF, pk, packed, get_flat _ _ arepT_eq]

theorem modelF_eq : modelF = modelCode := by
  funext a; simp only [modelF, modelCode, pk, packed, get_flat _ _ potT_eq, get_flat _ _ slT_eq]

/-! ## Paged tables -/

def ipF : Nat → Nat := fun w => if w<1280 then FastTable.get 0 ipT w else ipWord w
def wtF : Nat → Nat := fun w => if w<1024 then FastTable.get 0 wtT w else wtWord w
def ggF : Nat → Nat := fun w => if w<3200 then FastTable.get 0 ggT w else ggWord w
def entF : Nat → Nat := fun w => if w<1008 then FastTable.get 0 entT w else entWord w

theorem ipF_eq : ipF = ipWord := ipT_tab
theorem wtF_eq : wtF = wtWord := wtT_tab
theorem ggF_eq : ggF = ggWord := ggT_tab
theorem entF_eq : entF = entWord := entT_tab

def positionF (i : Nat) := pk ipF 7 i
def wordTagF (i : Nat) := pk wtF 64 i
def groupGuessF (i : Nat) := pk ggF 15 i
def entryF (i : Nat) := pk entF 50 i

theorem positionF_eq : positionF = incidencePosition := by
  funext i
  have h1 : i/4096 = i/32/128 := by omega
  have h2 : i/512%8 = i/32/16%8 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [positionF, ipF_eq, pk, ipWord, incidencePosition, packed, h1, h2, h3, h4]

theorem wordTagF_eq : wordTagF = wordTag := by
  funext i
  have h1 : i/8192 = i/32/256 := by omega
  have h2 : i/512%16 = i/32/16%16 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [wordTagF, wtF_eq, pk, wtWord, wordTag, packed, h1, h2, h3, h4]

theorem groupGuessF_eq : groupGuessF = groupGuess := by
  funext i
  have h1 : i/4096 = i/32/128 := by omega
  have h2 : i/512%8 = i/32/16%8 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [groupGuessF, ggF_eq, pk, ggWord, groupGuess, packed, h1, h2, h3, h4]

theorem entryF_eq : entryF = entry := by
  funext i
  have h1 : i/256 = i/32/8 := by omega
  have h3 : i%256/32 = i/32%8 := by omega
  have h4 : i%256%32 = i%32 := by omega
  simp only [entryF, entF_eq, pk, entWord, entry, chunkGet, packed, h1, h3, h4]

/-! ## Corner index -/

def membershipF (a : Nat) :=
  let lo := startF (rankOfF a)
  let hi := startF (rankOfF a+1)
  let offset := positionF a
  decide (lo+offset<hi) && (cornerF (lo+offset)==a)

def quickIndexF (a : Nat) :=
  let r := repF (dirF a)
  !(validFace a) || (membershipF a && decide (r<37737 ∧ angleF a=angleF r) &&
    validFace r && slotValid (sheetOf a) (labelF (faceOf a) (cornerOf a)))

theorem quickIndexF_eq : quickIndexF = quickIndex := by
  funext a
  simp only [quickIndexF, membershipF, quickIndex, quickMembership, repF_eq, dirF_eq, startF_eq,
    rankOfF_eq, positionF_eq, cornerF_eq, angleF_eq, labelF_eq]

theorem quickIndexF_indexed : quickIndexF = indexedIndex := by
  rw [quickIndexF_eq]; funext a; exact (indexedIndex_eq a).symm

/-! ## Stamps -/

def stampF (a : Nat) := !validFace a || (faceStampF a==rankOfF a*131072+modelF a)

theorem stampF_eq : stampF = stampTest := by
  funext a; simp only [stampF, stampTest, faceStampF_eq, rankOfF_eq, modelF_eq]

theorem stampF_indexed : stampF = indexedStamp := by
  rw [stampF_eq]; funext a; exact (indexedStamp_eq a).symm

/-! ## Tags -/

def quickKeyF (a b e c : Nat) :=
  (((faceStampF a/131072*65536+dirF e)*131072+faceStampF a%131072)*131072+faceStampF b%131072)*4+c

def tagF (i : Nat) :=
  let x := entryF i
  wordTagF i==quickKeyF (x%65536) ((x >>> 16)%65536) ((x >>> 32)%65536) (x >>> 48) &&
    decide (x >>> 48<4)

theorem tagF_eq : tagF = quickTagTest := by
  funext i
  simp only [tagF, quickKeyF, quickTagTest, quickKey, entryA, entryB, entryE, entryC, entryF_eq,
    wordTagF_eq, faceStampF_eq, dirF_eq]
  rfl

/-! ## Group checks -/

def taggedF (s : Nat) (first : Bool) (k c : Nat) :=
  let a := groupInfoF s/4096/536870912
  let b := groupInfoF s/4096%536870912
  let d := dirF (3*(a/3)+k)
  if first then groupKey (faceStampF a) b d c else groupKey b (faceStampF a) d c

def groupCheckF (s : Nat) := [1,2].all fun c => [true,false].all fun first =>
  (List.range 3).all fun k =>
    !((maskTripleF s first c >>> k)%2==1) ||
      (let i := groupGuessF (12*s+6*(c-1)+(if first then 0 else 3)+k)
       decide (i<caseCount) && (taggedF s first k c == wordTagF i))

theorem groupCheckF_eq : groupCheckF = groupCheck := by
  funext s
  simp only [groupCheckF, taggedF, maskTripleF, groupCheck, maskHit, maskTriple, candidateSlot,
    taggedGroup, groupOwner, groupOther, groupInfoF_eq, faceStampF_eq, dirF_eq, groupGuessF_eq,
    wordTagF_eq]
  rfl

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
