module

public import ConvexUnfolding.Nets.Tables.ReliefLookupTreesCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Pair and coverage checks through the literal word trees

Twins of the corner, angle, start, group, stamp, rank and label lookups that read the literal
trees of `ReliefLookupTrees`, and twins of `groupPair`, `neighborCheck` and `indexedCoverage`
built from them. Every twin is proved equal to the original, so a certificate about the original
check can be rewritten to the twin before the kernel evaluates it. The kernel then never rebuilds
a lookup tree or walks the face list, in any declaration.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-- Field `i` of width `bits` of a table whose word `w` is `W w`, 32 fields to a word. -/
def pk (W : Nat → Nat) (bits i : Nat) : Nat := (W (i/32) >>> (i%32*bits)) % 2^bits

/-! ## Flat tables -/

def cornerF (i : Nat) := pk (FastTable.get 0 cornT) 16 i
def startF (i : Nat) := pk (FastTable.get 0 startT) 16 i
def angleF (i : Nat) := pk (FastTable.get 0 angT) 15 i / 2
def positiveF (i : Nat) := pk (FastTable.get 0 angT) 15 i % 2 == 1

theorem cornerF_packed : cornerF = packed vertexCorners 16 := by
  funext i; simp only [cornerF, pk, packed, get_flat _ _ cornT_eq]

theorem cornerF_eq : cornerF = quickCorner := by
  rw [cornerF_packed]; funext i; exact (quickCorner_eq i).symm

theorem startF_packed : startF = packed vertexStart 16 := by
  funext i; simp only [startF, pk, packed, get_flat _ _ startT_eq]

theorem startF_eq : startF = quickStart := by
  rw [startF_packed]; funext i; exact (quickStart_eq i).symm

theorem angleF_eq : angleF = quickAngle := by
  funext i; rw [quickAngle_eq]; simp only [angleF, angleOf, pk, packed, get_flat _ _ angT_eq]

theorem positiveF_eq : positiveF = quickPositive := by
  funext i; rw [quickPositive_eq]; simp only [positiveF, forwardPositive, pk, packed, get_flat _ _ angT_eq]

/-! ## Paged tables -/

def gaF : Nat → Nat := fun w => if w<1280 then FastTable.get 0 gaT w else gaWord w
def giF : Nat → Nat := fun w => if w<384 then FastTable.get 0 giT w else giWord w
def fsF : Nat → Nat := fun w => if w<1280 then FastTable.get 0 fsT w else fsWord w
def rkF : Nat → Nat := fun w => if w<400 then FastTable.get 0 rkT w else rkWord w

theorem gaF_eq : gaF = gaWord := gaT_tab
theorem giF_eq : giF = giWord := giT_tab
theorem fsF_eq : fsF = fsWord := fsT_tab
theorem rkF_eq : rkF = rkWord := rkT_tab

def groupAddressF (i : Nat) := pk gaF 18 i
def groupInfoF (i : Nat) := pk giF 57 i
def faceStampF (i : Nat) := pk fsF 29 i
def rankAtF (j w : Nat) := (rkF ((901*j+w)/16) >>> (12*((901*j+w)%16))) % 2^12

theorem groupAddressF_eq : groupAddressF = groupAddress := by
  funext i
  have h1 : i/4096 = i/32/128 := by omega
  have h2 : i/512%8 = i/32/16%8 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [groupAddressF, gaF_eq, pk, gaWord, groupAddress, packed, h1, h2, h3, h4]

theorem groupInfoF_eq : groupInfoF = groupInfo := by
  funext i
  have h1 : i/4096 = i/32/128 := by omega
  have h2 : i/512%8 = i/32/16%8 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [groupInfoF, giF_eq, pk, giWord, groupInfo, packed, h1, h2, h3, h4]

theorem faceStampF_eq : faceStampF = faceStamp := by
  funext i
  have h1 : i/8192 = i/32/256 := by omega
  have h2 : i/512%16 = i/32/16%16 := by omega
  have h3 : i%512/32 = i/32%16 := by omega
  have h4 : i%512%32 = i%32 := by omega
  simp only [faceStampF, fsF_eq, pk, fsWord, faceStamp, packed, h1, h2, h3, h4]

theorem rankAtF_eq : rankAtF = rankAt := by
  funext j w
  have h1 : (901*j+w)/256 = (901*j+w)/16/16 := by omega
  simp only [rankAtF, rkF_eq, rkWord, rankAt, ExteriorAtlas.unpack, h1]

/-! ## Face labels -/

def labelF (f k : Nat) := ConvexUnfolding.SectionI.HGT.corner (FastTable.get (0,0,0) f0T f) k

theorem labelF_eq : labelF = label := by
  funext f k; simp only [labelF, label, f0T_eq, FastTable.get_ofList, F0]

def rankOfF (a : Nat) := rankAtF (sheetOf a) (labelF (faceOf a) (cornerOf a))

theorem rankOfF_eq : rankOfF = rankOf := by
  funext a; simp only [rankOfF, rankOf, rankAtF_eq, labelF_eq]

/-! ## Pair checks -/

def groupForF (a b : Nat) := groupAddressF a/16+groupAddressF b%16
def groupLinkF (s a b : Nat) := decide (s<groupCount) &&
  (groupInfoF s/4096==a*536870912+faceStampF b) && decide (faceStampF b<536870912)
def maskTripleF (s : Nat) (first : Bool) (c : Nat) :=
  (groupInfoF s >>> (6*(c-1)+(if first then 0 else 3)))%8
def groupHorizontalF (a b e : Nat) :=
  sheetOf a==6 && sheetOf b==6 && decide (labelF (faceOf a) (cornerOf a)<2) && angleF e==4413
def caseSupportedF (a b : Nat) (first : Bool) (k : Nat) :=
  fastSupported angleF positiveF a b (carrier a b first k)
def groupAxisF (a b s : Nat) (first : Bool) (c : Nat) :=
  let bits := maskTripleF s first c
  bits==7 || (List.range 3).all fun k =>
    (bits >>> k)%2==1 || !(caseSupportedF a b first k) || groupHorizontalF a b (carrier a b first k)
def groupPairF (a b : Nat) :=
  (a/3==b/3) || (sheetOf a != 6 && sheetOf a==sheetOf b) || !(rootCompatible b 0) ||
  (let s := groupForF a b
   let t := groupForF b a
   groupLinkF s a b && groupLinkF t b a &&
     [1,2].all fun c => !(rootCompatible a c) || (groupAxisF a b s true c && groupAxisF a b t false c))

theorem groupPairF_eq : groupPairF = groupPair := by
  funext a b
  simp only [groupPairF, groupForF, groupLinkF, groupAxisF, maskTripleF, groupHorizontalF,
    caseSupportedF, groupAddressF_eq, groupInfoF_eq, faceStampF_eq, labelF_eq, angleF_eq,
    positiveF_eq]
  rfl

def neighborCheckF (a i : Nat) := groupPairF a (cornerF i)

theorem neighborCheckF_eq : neighborCheckF = neighborCheck := by
  funext a i; simp only [neighborCheckF, neighborCheck, checkedPair, groupPairF_eq, cornerF_eq]

/-! ## Coverage of the incidence list of a corner -/

def readyF (a : Nat) := validFace a && slotValid (sheetOf a) (labelF (faceOf a) (cornerOf a))

def coverageF (a : Nat) :=
  let r := rankOfF a
  let lo := startF r
  !(readyF a) || (List.range' lo (startF (r+1)-lo)).all fun i => groupPairF a (cornerF i)

theorem coverageF_eq : coverageF = indexedCoverage := by
  funext a
  simp only [coverageF, readyF, rankOfF_eq, labelF_eq, startF_eq, cornerF_eq, groupPairF_eq,
    indexedCoverage, indexedReady, indexedRank_eq, indexedLabel_eq, checkedPair]

theorem coverageF_check : coverageF = checkCoverage := by
  rw [coverageF_eq]; exact funext indexedCoverage_eq

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
