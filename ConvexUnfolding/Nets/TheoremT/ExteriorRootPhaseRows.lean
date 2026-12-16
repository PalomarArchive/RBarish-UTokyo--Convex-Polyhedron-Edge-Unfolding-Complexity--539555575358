module

public import ConvexUnfolding.Nets.Tables.ReliefPacketRootGrid
public import ConvexUnfolding.Nets.Tables.ReliefBaseHeights
public import ConvexUnfolding.Nets.TheoremT.ExteriorPortFields
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Horizontal source-contact rows at the two incident root bridges
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorRootRows
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionC.FixedGuardConstruction ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.CanB ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ReliefPackets

theorem root_base_height (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o) (v : Nat) (hv : v<3) :
    heightsAt (refH o) reliefZero v=0 := by
  have hb : v∉birthLabels := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> decide +kernel
  rw [heightsAt_outside _ _ _ hb]
  obtain ⟨r,hr,hp⟩ := Con.RefSem.refPoint_prelim_closed x src hx o ho v (by omega)
  have hc := List.all_eq_true.mp rootHeight_checked v (List.mem_range.mpr hv)
  rw [hr] at hc
  simp only [rootHeightCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hh,hg⟩,hb0⟩,hb1⟩,hb2⟩,_⟩ := hc
  rw [sourceShift_small _ _ (by omega)] at hp
  unfold refH
  rw [hp]
  change (r.pt glob _ _ _ _ _ 0).z=0
  unfold VRec.pt
  rw [hh,hg,hb0,hb1,hb2]
  grind

theorem fixed_source_phase (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (i : Nat) :
    refPhase (lP P N (layoutOf P N e)) i=refPhase fpPt i := by
  have h0 := lP_small_footprint P N e hP 0 (by decide)
  have h1 := lP_small_footprint P N e hP 1 (by decide)
  have h2 := lP_small_footprint P N e hP 2 (by decide)
  have hb (p : Q2) : bary (lP P N (layoutOf P N e)) p=bary fpPt p := by unfold bary; rw [h0,h1,h2]
  simp only [refPhase,sourcePhases,hb,h0,h2]

theorem bridge_numbers : bridgeFace 0=140 ∧ bridgeFace 1=281 ∧ bridgeFace 2=286 := by decide +kernel

theorem bridge_endpoint_code (i z : Nat) (hi : i<3) (hz : z<2) (k : Fin 3)
    (he : fpPt (Labels.labelAt (portLabels i) k)=fpPt z) :
    Labels.labelAt (portLabels i) k=z := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;>
    rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl
  all_goals first | rfl | exact False.elim ((by decide +kernel : ¬_) he)

theorem bridge_endpoint_phase (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (hh : ∀ v, v<3 → H v=0)
    (i z : Nat) (hi : i<3) (hz : z<2) (k : Fin 3)
    (hp : tableCorner P N e (bridgeFace i) k=fpPt z) :
    nominalValue P H nuC circumC N e (bridgeFace i) k.val=phaseAt (refPhase fpPt i) (fpPt z) := by
  obtain ⟨_,_,hc0,_⟩ := cyclic_port_labels N hN i hi
  have hlt : bridgeFace i<1797 := Nat.lt_trans (port_faces_upper i hi) (show 561<1797 by decide)
  have hpts (a : Fin 3) : corner (nominalLayout P N e (bridgeFace i)) a=P (Labels.labelAt (portLabels i) a) := by
    rw [upper_nominal_corner P N e (bridgeFace i) (port_faces_upper i hi) a,port_exterior_labels N i hi]
  have hco (a : Fin 3) : Labels.labelAt (portLabels i) a<285 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases SectionI.Fib.CP.fin3 a with rfl|rfl|rfl <;> decide
  have ht (v : Nat) (hv : v<285) : P v=fpPt v := by
    have h := hP v (by omega); rwa [sourceShift_small _ _ hv] at h
  have hpk := (nominal_corner_table P N e (bridgeFace i) k).trans hp
  have hcode := bridge_endpoint_code i z hi hz k ((ht _ (hco k)).symm.trans ((hpts k).symm.trans hpk))
  have heights (a : Fin 3) : nominalHeight P H N e (bridgeFace i) a=H (Labels.labelAt (portLabels i) a) := by
    change tableHeight P H N e (bridgeFace i) a=_
    rw [table_height_original P H N e (bridgeFace i) hlt a,port_exterior_labels N i hi]
  have hcap := model_capS_equal P H N e hP hd (bridgeFace i) hlt 0 k
    (by rw [heights,heights,hc0,hcode,hh i hi,hh z (by omega)])
  have hfirst := hpts 0
  rw [hc0,ht i (by omega)] at hfirst
  rw [hpk,hfirst,←lP_small_footprint P N e hP i (by omega)] at hcap
  change valueOf P H nuC circumC N e (bridgeFace i) k.val=_
  unfold valueOf
  rw [triList_getD_corner _ k.val k.isLt,←nominalLayout_corner,hpk,
    bridge_nominal_coeff P H N hN e hd nuC circumC i hi,Option.getD_some]
  change fieldAt P H N (layoutOf P N e) (bridgeFace i)
    ((refPhase (lP P N (layoutOf P N e)) i).1,sub2 (refPhase (lP P N (layoutOf P N e)) i).2
      (capS P H N (layoutOf P N e) (bridgeFace i) (lP P N (layoutOf P N e) i))) (fpPt z)=_
  rw [fixed_source_phase P N e hP i]
  apply Prod.ext <;> simp only [fieldAt,hcap,phaseAt,sub2,add2,scale2] <;> grind

theorem horizontal_bridge_jump (z i j : Nat) (h : (z=0 ∧ i=0 ∧ j=2) ∨ (z=1 ∧ i=0 ∧ j=1))
    : (phaseAt (refPhase fpPt i) (fpPt z)).2≠(phaseAt (refPhase fpPt j) (fpPt z)).2 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem bridge_pair_constant (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (hh : ∀ v, v<3 → heightsAt H reliefZero v=0)
    (f g : Nat) (r : Row) (ha : r.1<3) (hb : r.2.1<3) (dx : r.2.2.1≠0) (dy : r.2.2.2=0)
    (z : Nat) (hz : z<2)
    (hp : tableCorner P N e f ⟨r.1,ha⟩=fpPt z) (hq : tableCorner P N e g ⟨r.2.1,hb⟩=fpPt z)
    (faces : let j := if z=0 then 286 else 281; (f=140 ∧ g=j) ∨ (f=j ∧ g=140)) :
    (compileRow P H nuC circumC N e f g r).constant≠0 := by
  let j := if z=0 then 2 else 1
  have hj : j<3 := by simp only [j]; split <;> decide
  have hcode : (z=0 ∧ 0=0 ∧ j=2) ∨ (z=1 ∧ 0=0 ∧ j=1) := by
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> decide
  have hf : (f=bridgeFace 0 ∧ g=bridgeFace j) ∨ (f=bridgeFace j ∧ g=bridgeFace 0) := by
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;>
      simpa only [j,ite_true,show ¬(1=0) by decide,ite_false,bridge_numbers.1,bridge_numbers.2.1,bridge_numbers.2.2] using faces
  have hn := horizontal_bridge_jump z 0 j hcode
  change det2 r.2.2 (sub2 (nominalValue P (heightsAt H reliefZero) nuC circumC N e g r.2.1)
    (nominalValue P (heightsAt H reliefZero) nuC circumC N e f r.1))≠0
  rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals rw [bridge_endpoint_phase P _ N hN e hP hd hh _ z (by first | exact hj | decide) hz _ hq,
      bridge_endpoint_phase P _ N hN e hP hd hh _ z (by first | exact hj | decide) hz _ hp]
  all_goals unfold det2 sub2; rw [dy,Rat.zero_mul]
  all_goals
    intro he
    have hx := (show ∀ a : Rat, a-0=0 → a=0 from by intro a h; grind) _ he
    rcases Rat.mul_eq_zero.mp hx with h|h
    · exact dx h
    · exact hn (by grind)

#print axioms bridge_pair_constant
end ConvexUnfolding.SectionK.ExteriorRootRows
