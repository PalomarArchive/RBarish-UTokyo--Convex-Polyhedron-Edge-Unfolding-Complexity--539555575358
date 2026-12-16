module
public import ConvexUnfolding.Nets.Tables.HeightActual
public import ConvexUnfolding.Nets.Tables.ReliefBaseHeights
public import ConvexUnfolding.Nets.Tables.RootBaselineActual

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The coarse height and its four corrections on the fixed labels
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcT srcN)
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (sh)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def coarseRaw (w : Nat) : Rat := ((heightRecord w).h0.val:Rat)/(glob.dh:Rat)
def tinyRaw (w : Nat) : Rat := if oldLabel w then ((heightRecord w).g.val:Rat)/(glob.dh:Rat) else 0
def hatLabel : Nat → Nat | 0 => 78 | 1 => 79 | _ => 148
def rawHat (i w : Nat) : Rat := if w=hatLabel i then 1 else 0
def templateLift (N : Nat) (K : Nat → Rat) (v : Nat) := K (Con.RefSem.unshift N v)
def coarseModel (b : Nat → Rat) (w : Nat) : Rat := coarseRaw w+
  b 0*rawHat 0 w+b 1*rawHat 1 w+b 2*rawHat 2 w
def selectedCoarse (T : Nat) := coarseModel (fun i => baselineRelief i T)

theorem templateLift_shift (N : Nat) (K : Nat → Rat) (w : Nat) :
    templateLift N K (sh N w)=K w := congrArg K (Con.RefSem.unshift_shift N w)

private def tableControls (w : Nat) : Bool :=
  let r := heightRecord w
  decide (((r.b0.val:Rat)/(glob.dh:Rat))*power 350=rawHat 0 w ∧
    ((r.b1.val:Rat)/(glob.dh:Rat))*power 350=rawHat 1 w ∧
    ((r.b2.val:Rat)/(glob.dh:Rat))*power 350=rawHat 2 w)

set_option maxRecDepth 20000 in
private theorem tab_control : (List.range 901).all tableControls=true := by decide +kernel

theorem base_at_old (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (w : Nat) (hw : w<901) (hold : oldLabel w=true) :
    heightsAt (refH o) reliefZero (sh (srcN x) w)=selectedCoarse (srcT x) w+
      (1/(srcT x:Rat))*tinyRaw w := by
  have old : oldLabel (sh (srcN x) w)=true := by
    simp only [oldLabel,decide_eq_true_eq] at hold ⊢
    unfold sh SectionC.FixedGuardConstruction.sourceShift
    split <;> omega
  rw [heightsAt_outside _ _ _ (not_born _ old),preliminary_height_base x src hx o ho _ (notSrc_shift _ _),
    baseHeight_shift]
  have hc := List.all_eq_true.mp tab_control w (List.mem_range.mpr hw)
  simp only [tableControls,decide_eq_true_eq] at hc
  obtain ⟨h0,h1,h2⟩ := hc
  simp only [recordBaseHeight,psum_succ,psum_zero,heightCoeff,inputParameters,Con.boxPoint,
    selectedCoarse,coarseModel,coarseRaw,tinyRaw,hold,ite_true,boxCoord]
  simp only [Rat.div_def] at h0 h1 h2 ⊢
  grind

private def childIndex (w : Nat) := if w<78 then w-10 else w-12
private theorem child_labels : (List.range 148).all (fun w => oldLabel w || (bsk (childIndex w)).1==w)=true := by decide +kernel

private def uncorrected (w : Nat) : Bool := decide (rawHat 0 w=0 ∧ rawHat 1 w=0 ∧ rawHat 2 w=0 ∧ tinyRaw w=0)
private def birthCoarseCheck (b : BirthRec) : Bool :=
  let (w,(p,q,r),u,v,t) := b
  decide (p<w ∧ q<w ∧ r<w ∧ coarseRaw w=u*coarseRaw p+v*coarseRaw q+t*coarseRaw r) &&
    uncorrected w && uncorrected p && uncorrected q && uncorrected r
set_option maxRecDepth 20000 in
private theorem birth_coarse : activeBirths.all birthCoarseCheck=true := by decide +kernel

theorem base_height_template (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (w : Nat) (hw : w<901) :
    heightsAt (refH o) reliefZero (sh (srcN x) w)=selectedCoarse (srcT x) w+
      (1/(srcT x:Rat))*tinyRaw w := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases hold : oldLabel w=true
    · exact base_at_old x src hx o ho w hw hold
    have small : w<148 := by simp only [oldLabel,decide_eq_true_eq] at hold; omega
    have hk : childIndex w<activeBirths.length := by
      rw [activeBirths_length]
      simp only [oldLabel,decide_eq_true_eq] at hold
      unfold childIndex
      split <;> omega
    have eqw := List.all_eq_true.mp child_labels w (List.mem_range.mpr small)
    simp only [Bool.or_eq_true,beq_iff_eq] at eqw
    have hz := eqw.resolve_left hold
    rw [bsk_eq _ hk] at hz
    let b := activeBirths[childIndex w]
    change b.1=w at hz
    have hfacts := List.all_eq_true.mp birth_coarse b (List.getElem_mem hk)
    change (((decide (_ ∧ _ ∧ _ ∧ _) && uncorrected b.1) && uncorrected b.2.1.1) &&
      uncorrected b.2.1.2.1) && uncorrected b.2.1.2.2=true at hfacts
    simp only [Bool.and_eq_true,uncorrected,decide_eq_true_eq] at hfacts
    obtain ⟨⟨⟨⟨⟨hp,hq,hr,heq⟩,hZ⟩,hP⟩,hQ⟩,hR⟩ := hfacts
    have hs (p : Nat) (h : p≤b.1) : sh (srcN x) p=p :=
      SectionH.CountingExterior.ExteriorMesh.sh_small (by omega)
    have clean (p : Nat) (h : rawHat 0 p=0 ∧ rawHat 1 p=0 ∧ rawHat 2 p=0 ∧ tinyRaw p=0) :
        selectedCoarse (srcT x) p+(1/(srcT x:Rat))*tinyRaw p=coarseRaw p := by
      simp only [selectedCoarse,coarseModel,h.1,h.2.1,h.2.2.1,h.2.2.2,Rat.mul_zero,Rat.add_zero]
    have recu (p : Nat) (h : p<b.1) (hh : rawHat 0 p=0 ∧ rawHat 1 p=0 ∧ rawHat 2 p=0 ∧ tinyRaw p=0) :
        heightsAt (refH o) reliefZero p=coarseRaw p := by
      have yy := (ih p (by omega) (by omega)).trans (clean p hh)
      rwa [hs _ (by omega)] at yy
    rw [←hz,hs _ (Nat.le_refl _),clean _ hZ]
    have hv := heightsAt_birth (refH o) reliefZero (childIndex w) hk
    change heightsAt _ _ b.1=_ at hv
    rw [hv]
    change _*heightsAt _ _ b.2.1.1+_*heightsAt _ _ b.2.1.2.1+_*heightsAt _ _ b.2.1.2.2+0=_
    rw [recu b.2.1.1 hp hP,recu b.2.1.2.1 hq hQ,recu b.2.1.2.2 hr hR,Rat.add_zero]
    exact heq.symm

#print axioms base_height_template
end ConvexUnfolding.SectionK.ReliefPackets
