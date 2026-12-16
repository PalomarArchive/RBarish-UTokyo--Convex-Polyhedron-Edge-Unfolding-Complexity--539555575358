module
public import ConvexUnfolding.Nets.Tables.ReliefWindingCounts
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProjection
public import ConvexUnfolding.Nets.Tables.ReliefCoarseNamedStep
public import ConvexUnfolding.Nets.Tables.ReliefCaseRoots
public import ConvexUnfolding.Nets.Tables.ReliefWindingNormalization

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Root and hinge equations for the four actual response fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.SectionK.ExteriorRootRows

set_option maxRecDepth 16000

def basisPair (P : Nat → Q2) (N : Nat) (e : W) (b f : Nat) :=
  let K := nominalPair P (templateLift N (basicHeight b)) nuC circumC N e f
  if b=0 then K else subTriple K (nominalPair P (fun _ => 0) nuC circumC N e f)

def basisValue (P : Nat → Q2) (N : Nat) (e : W) (b f i : Nat) :=
  let V := nominalValue P (templateLift N (basicHeight b)) nuC circumC N e f i
  if b=0 then V else sub2 V (nominalValue P (fun _ => 0) nuC circumC N e f i)

theorem zero_cap (P : Nat → Q2) (N : Nat) (e : W) (f : Nat) :
    capG P (fun _ => 0) N (layoutOf P N e) f=(0,0) := gradient_zero _ _ _ rfl rfl rfl

theorem zero_strain (p : Q2) : HGT.strain (0,0) p=(0,0) := by
  simp only [HGT.strain,scale2,Rat.mul_zero]

theorem zero_change (p : Q2) : change (0,0) (0,0) p=tripleZero := by
  dsimp [change,tripleZero,zero_strain,det2,scale2,sub2,add2,J2]
  grind

theorem basis_row (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat) (r : Row) (b : Nat) :
    basisResponse (fun F => rowValue P (templateLift N F) nuC circumC N e f g r) b=
      det2 r.2.2 (sub2 (basisValue P N e b g r.2.1) (basisValue P N e b f r.1)) := by
  by_cases hb : b=0
  · subst b; rfl
  · simp only [basisResponse,basisValue,basicHeight,hb,if_false,rowValue,det2,sub2]
    change _=_
    have eq : templateLift N (fun _ => 0)=(fun _ => 0) := rfl
    have eh : basicHeight b=rawHat (b-1) := by funext w; simp only [basicHeight,hb,if_false]
    simp only [eq,eh]; grind

theorem value_formula (P : Nat → Q2) (N : Nat) (e : W) (H : Nat → Rat) (f : Nat) (i : Fin 3) :
    nominalValue P H nuC circumC N e f i=rigidAt (capG P H N (layoutOf P N e) f)
      (nominalPair P H nuC circumC N e f) (tableCorner P N e f i) := by
  change valueOf P H nuC circumC N e f i=_
  unfold valueOf
  rw [triList_getD_corner _ _ i.isLt]; rfl

theorem basis_value_at (P : Nat → Q2) (N : Nat) (e : W) (b f : Nat) (i : Fin 3) :
    basisValue P N e b f i=rigidAt (capG P (templateLift N (basicHeight b)) N (layoutOf P N e) f)
      (basisPair P N e b f) (tableCorner P N e f i) := by
  simp only [basisValue,basisPair,value_formula,zero_cap]
  split
  · rfl
  · simp only [rigidAt,zero_strain,HGT.killing,subTriple,add2,scale2,sub2,J2]
    apply Prod.ext <;> dsimp only <;> grind

theorem basis_root (P : Nat → Q2) (N : Nat) (e : W) (hN : 0<N) (hP : FootprintAt P N)
    (hd : decode N e=true) (c b : Nat) (hc : c<3)
    (hG : capG P (templateLift N (basicHeight b)) N (layoutOf P N e) (bridgeFace c)=slope 6 (rootId c) b) :
    basisPair P N e b (bridgeFace c)=rootField c b := by
  let L := layoutOf P N e
  let F := templateLift N (basicHeight b)
  have root (H : Nat → Rat) : nominalPair P H nuC circumC N e (bridgeFace c)=
      ((refPhase fpPt c).1,sub2 (refPhase fpPt c).2 (HGT.strain (capG P H N L (bridgeFace c)) (placedPoint 6 c))) := by
    unfold nominalPair
    rw [bridge_nominal_coeff _ _ _ hN _ hd _ _ _ hc,Option.getD_some]
    have pt := lP_small_footprint P N e hP c (by omega)
    have p0 : placedPoint 6 c=fpPt c := relative_image (6:Fin 7) c (by omega)
    change ((refPhase (lP P N L) c).1,sub2 (refPhase (lP P N L) c).2
      (HGT.strain (capG P H N L (bridgeFace c)) (lP P N L c)))=_
    rw [fixed_source_phase P N e hP c,pt,p0]
  simp only [basisPair,root,show capG P (fun _ => 0) N L (bridgeFace c)=(0,0) from zero_cap _ _ _ _,zero_strain,rootField]
  change capG P F N L (bridgeFace c)=_ at hG
  rw [show capG P (templateLift N (basicHeight b)) N L (bridgeFace c)=_ from hG]
  split
  · rfl
  · apply Prod.ext
    · simp only [subTriple,tripleZero,Rat.sub_self]
    · apply Prod.ext <;> simp only [subTriple,sub2,tripleZero] <;> grind

set_option maxHeartbeats 1800000 in
theorem basis_hinge (P : Nat → Q2) (N : Nat) (e : W) (hN : 0<N) (hP : FootprintAt P N)
    (hd : decode N e=true) (b : Nat) (h : Nat × Nat × Nat × Nat)
    (hm : h∈selectedHinges N e (layoutOf P N e)) :
    let L := layoutOf P N e
    let G := capG P (templateLift N (basicHeight b)) N L
    basisPair P N e b h.2.1=addTriple (basisPair P N e b h.1)
      (change (G h.1) (G h.2.1) (lP P N L h.2.2.1)) := by
  intro L G
  let F := templateLift N (basicHeight b)
  let K := fun H => nominalPair P H nuC circumC N e
  have step (H : Nat → Rat) : K H h.2.1=addTriple (K H h.1)
      (change (capG P H N L h.1) (capG P H N L h.2.1) (lP P N L h.2.2.1)) := by
    obtain ⟨hw,ht⟩ := retained_step_named P H nuC circumC N hN e hP hd h hm
    apply Prod.ext
    · dsimp only [K,change,addTriple]; rw [hw]; grind
    · exact ht
  have flat := step (fun _ => 0)
  simp only [L,zero_cap,zero_change,addTriple,tripleZero,add2,Rat.add_zero] at flat
  have flatEq : K (fun _ => 0) h.2.1=K (fun _ => 0) h.1 := flat
  change (if b=0 then K F h.2.1 else subTriple (K F h.2.1) (K (fun _ => 0) h.2.1))=
    addTriple (if b=0 then K F h.1 else subTriple (K F h.1) (K (fun _ => 0) h.1)) _
  rw [flatEq,step F]
  split
  · rfl
  · apply Prod.ext
    · dsimp only [subTriple,addTriple]; grind
    · apply Prod.ext <;> dsimp only [subTriple,addTriple,sub2,add2] <;> grind

#print axioms basis_root
#print axioms basis_hinge
end ConvexUnfolding.SectionK.ReliefPackets.Winding
