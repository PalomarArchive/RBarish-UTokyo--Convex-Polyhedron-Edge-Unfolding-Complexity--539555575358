module
public import ConvexUnfolding.Nets.Tables.ReliefContactGroupSound
public import ConvexUnfolding.Nets.Tables.ReliefAngleSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rank incidence and support of emitted contact representatives
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.ExteriorAtlas

def readyCorner (a : Nat) : Bool :=
  validFace a && slotValid (sheetOf a) (label (faceOf a) (cornerOf a))

def horizontalFast (a b e : Nat) :=
  sheetOf a==6 && sheetOf b==6 && decide (label (faceOf a) (cornerOf a)<2) && angleOf e==4413

theorem groupHorizontal_eq (a b e : Nat) : groupHorizontal a b e=horizontalFast a b e := by
  simp only [groupHorizontal,horizontalFast,quickAngle_eq]

def checkedPair (a b : Nat) := groupPair a b

def checkCoverage (a : Nat) := !(readyCorner a) || (incidence (rankOf a)).all (checkedPair a)

theorem covered_of_checks (checked : ∀ s : Nat, s<groupCount → groupCheck s=true)
    (a b : Nat) (first : Bool) (k c : Nat)
    (ha : readyCorner a=true) (hc : c=1 ∨ c=2) (hk : k<3)
    (hm : b∈incidence (rankOf a)) (hv : caseValid a b first k c 0=true)
    (hfast : fastCaseSupported a b first k=true) (hflat : horizontalFast a b (carrier a b first k)=false)
    (hcov : checkCoverage a=true) :
    ∃ i, i<caseCount ∧ fastKey a b (carrier a b first k) c=wordTag i := by
  simp only [checkCoverage,ha,Bool.not_true,Bool.false_or] at hcov
  have hp := List.all_eq_true.mp hcov b hm
  have bounds := hv
  simp only [caseValid,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at bounds
  obtain ⟨⟨⟨⟨⟨hab,hs⟩,hrA⟩,hrB⟩,_⟩,_⟩ := bounds
  have diff : (a/3 == b/3)=false := hab
  have impossible : (sheetOf a != 6 && sheetOf a==sheetOf b)=false := by
    rcases hs with h|h
    · simp [h]
    · simp only [h,Bool.and_false]
  exact group_witness checked a b first c k hc hk hp diff impossible hrA hrB
    ((quickCaseSupported_eq a b first k).trans hfast) ((groupHorizontal_eq _ _ _).trans hflat)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
