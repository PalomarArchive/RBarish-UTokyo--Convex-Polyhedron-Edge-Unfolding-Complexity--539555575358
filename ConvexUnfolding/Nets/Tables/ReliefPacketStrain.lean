module
public import ConvexUnfolding.Nets.Tables.ReliefPacketMasks
public import ConvexUnfolding.Nets.Tables.RootMassFaces
public import ConvexUnfolding.Nets.TheoremT.PortGeometry
public import ConvexUnfolding.Nets.TheoremT.OrientationFacts
public import ConvexUnfolding.Nets.Heights.Localize

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common displacement for the polarized strain of a stellar birth

On the support of a birth the older heights have one affine gradient.
Multiplying this gradient by the newborn height response gives one
displacement for all corner copies. On every lower face the newborn
height response vanishes.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.RationalTreeDevelopment

theorem nominal_height_template (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    nominalHeight P H N e q k=H (sh N (Labels.labelAt (F0 q) k)) := by
  change tableHeight P H N e q k=_
  rw [table_height_original _ _ _ _ q hq,X1H.extFaces_getD N q hq,labelAt_shift]

theorem upper_small (q : Nat) (hq : q<561) (k : Fin 3) : Labels.labelAt (F0 q) k<285 := by
  have h := (upper_spec q (by omega)).mp hq
  rcases Fib.CP.fin3 k with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem upper_in_literal (q : Nat) (hq : q<561) : F0 q∈upperLit := by
  rw [upperLit_eq]
  have hl : q<extFaces0.length := by rw [lengths_ok.2.2.1]; omega
  have hi : q<(extFaces0.take 561).length := by simp only [List.length_take]; omega
  have h := List.getElem_mem (l:=extFaces0.take 561) (n:=q) hi
  simpa only [F0,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some,
    List.getElem_take] using h

theorem packet_dichotomy (q j : Nat) (hq : q<561) (hj : j<136) :
    (∀ k, inM (spM.getD j 0) (Labels.labelAt (F0 q) k)=false) ∨
    (∀ k, inM (regM.getD j 0) (Labels.labelAt (F0 q) k)=true) := by
  have hh := packet_face_ok j hj _ (upper_in_literal q hq)
  simp only [packetFace,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    Bool.and_eq_true] at hh
  rcases hh with h|h
  · left
    intro k
    rcases Fib.CP.fin3 k with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · right
    intro k
    rcases Fib.CP.fin3 k with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2

theorem lower_shifted_off (N q : Nat) (hl : 561≤q) (hq : q<1797) (k : Fin 3) :
    let w := sh N (Labels.labelAt (F0 q) k)
    w<10 ∨ 148≤w := by
  have hh := RootMass.lower_face_labels q hl hq
  simp only [RootMass.lowerFaceCheck,Bool.and_eq_true,RootMass.lowerPoint,decide_eq_true_eq] at hh
  have one (v : Nat) (hv : (3≤v ∧ v<9) ∨ 285≤v) : sh N v<10 ∨ 148≤sh N v := by
    unfold sh sourceShift
    split <;> omega
  rcases Fib.CP.fin3 k with rfl|rfl|rfl
  · exact one _ hh.1.1
  · exact one _ hh.1.2
  · exact one _ hh.2

theorem product_strain (P : Nat → Q2) (H : Nat → Rat) (j : Nat) (hj : j<136)
    (hH : AffineOn P H (regM.getD j 0)) (N : Nat) (e : W) :
    ∃ g : Q2, ∀ q, q<1797 → ∀ a b : Fin 3,
      let t := nominalLayout P N e q
      let A := nominalHeight P H N e q
      let B := nominalHeight P (reliefResponse j) N e q
      dot2 (sub2 (corner t b) (corner t a)) (sub2 (scale2 (B b) g) (scale2 (B a) g))=
        (A b-A a)*(B b-B a) := by
  obtain ⟨c,g,haff⟩ := hH
  refine ⟨g,?_⟩
  intro q hq a b t A B
  by_cases h : q<561
  · have hv (k : Fin 3) := sh_small (N:=N) (upper_small q h k)
    have hk (F : Nat → Rat) (k : Fin 3) : nominalHeight P F N e q k=F (Labels.labelAt (F0 q) k) := by
      rw [nominal_height_template _ _ _ _ _ hq,hv k]
    rcases packet_dichotomy q j h hj with hoff|hin
    · have hz (k : Fin 3) : B k=0 := (hk _ k).trans (reliefResponse_off j hj _ (hoff k))
      rw [hz a,hz b]
      simp only [scale2,sub2,dot2,Rat.zero_mul,Rat.sub_self,Rat.mul_zero,Rat.add_zero]
    · have he (k : Fin 3) : A k=c+dot2 g (corner t k) := by
        change nominalHeight P H N e q k=c+dot2 g (corner (nominalLayout P N e q) k)
        rw [hk H k,haff _ (hin k),upper_nominal_corner P N e q h k,
          X1H.extFaces_getD N q hq,labelAt_shift,hv k]
      rw [he a,he b]
      simp only [dot2,sub2,scale2]
      grind
  · have hz (k : Fin 3) : B k=0 :=
      (nominal_height_template P _ N e q hq k).trans
        (reliefResponse_off j hj _ (support_off j hj _ (lower_shifted_off N q (by omega) hq k)))
    rw [hz a,hz b]
    simp only [scale2,sub2,dot2,Rat.zero_mul,Rat.sub_self,Rat.mul_zero,Rat.add_zero]

#print axioms product_strain
end ConvexUnfolding.SectionK.ReliefPackets
