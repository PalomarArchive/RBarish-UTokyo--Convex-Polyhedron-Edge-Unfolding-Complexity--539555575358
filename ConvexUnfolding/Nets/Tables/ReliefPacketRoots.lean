module
public import ConvexUnfolding.Nets.TheoremT.ExteriorReach
public import ConvexUnfolding.Nets.Tables.NominalFieldFormula
public import ConvexUnfolding.Nets.Tables.NominalHinge
public import ConvexUnfolding.Nets.Tables.HeightSlots

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three starting values in every decoded nominal field

The component labeling supplied by the decoder identifies the unique
propagation root on each bridge. The nominal selector therefore uses
exactly that bridge's phase and initial zero propagation coefficient.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase

set_option maxRecDepth 12000

theorem bridge_run_unique (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hd : decode N e=true) (c d : Nat) (hc : c<3) (hd' : d<3)
    (h : ((propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
      (bridgeFace c)).getD (bridgeFace d) none).isSome=true) : c=d := by
  let L := layoutOf P N e
  let sel := selectedHinges N e L
  obtain ⟨_,_,_,C,hstable,hport,_⟩ := decode_sound N hN e hd
  have hroot (i : Nat) (hi : i<3) : C (bridgeFace i+(2*N+1))=i := by
    simpa only [portOuter_eq N hN i hi,bridgeFace] using hport i hi
  have he := propagate_property P H N L sel (bridgeFace c) (selectedHinges_faces N e L)
    (Nat.lt_trans (port_faces_upper c hc) (by decide))
    (fun q => C (q+(2*N+1))=c) (hroot c hc) (q:=bridgeFace d) (hv:=h)
  apply Eq.symm
  rw [←hroot d hd']
  apply he
  intro f hf gab hm
  rcases gab with ⟨g,a,b⟩
  obtain ⟨h,hm,_,hor⟩ := mem_adjOf sel f g a b hm
  obtain ⟨i,hi,hib,hin,heq⟩ := mem_selectedHinges N e L h hm
  have hs := hstable i hi hib (isPortIdx_false N (X1H.isPortIdx_of_nonport N i hin))
  rw [extEnds_nonport N i hi hin] at hs
  rw [heq] at hor
  rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs.symm.trans hf
  · exact hs.trans hf

theorem unique_find {p : Nat → Bool} (c : Nat) (hc : c<3) (hp : p c=true)
    (hu : ∀ d, d<3 → p d=true → d=c) : [0,1,2].find? p=some c := by
  cases hh : [0,1,2].find? p with
  | none =>
    have hm : c∈[0,1,2] := by simp; omega
    exact False.elim ((List.find?_eq_none.mp hh c hm) hp)
  | some d =>
    have hm := List.mem_of_find?_eq_some hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    exact congrArg some (hu d (by omega) (List.find?_some hh))

theorem bridge_nominal_coeff (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hd : decode N e=true) (nu : Rat) (O : Q2) (c : Nat) (hc : c<3) :
    let L := layoutOf P N e
    let p := sourcePhases (lP P N L) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)
    let ph := p.getD c (0,(0,0))
    fieldOf P H nu O N e (bridgeFace c)=some
      (ph.1,sub2 ph.2 (capS P H N L (bridgeFace c) (lP P N L c))) := by
  intro L p ph
  let prop := propagate P H N L (selectedHinges N e L)
  let pred := fun d => ((prop (canonicalRoot d)).getD (bridgeFace c) none).isSome
  have hr : (prop (bridgeFace c)).getD (bridgeFace c) none=some (0,(0,0)) :=
    (propagate_closed P H N L _ _ (selectedHinges_faces N e L)
      (Nat.lt_trans (port_faces_upper c hc) (by decide))).1
  have hp : pred c=true := by change ((prop (bridgeFace c)).getD _ none).isSome=true; rw [hr]; rfl
  have hu := unique_find c hc hp (fun d hd' h => bridge_run_unique P H N hN e hd d c hd' hc h)
  have hf := fieldWith_at_selected (lP P N L) prop p (capS P H N L) (bridgeFace c) c hc
    (0,(0,0)) hu hr
  change fieldWith _ prop p _ (bridgeFace c)=_
  rw [hf]
  change some ((0:Rat)+ph.1,add2 (0,0) (sub2 ph.2 _))=_
  simp only [add2,Rat.zero_add,canonicalRoot,bridgeFace]

theorem bridge_value_congr (P : Nat → Q2) (H K : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hd : decode N e=true) (nu : Rat) (O : Q2) (i : Nat) (hi : i<3)
    (h : ∀ k : Fin 3, nominalHeight P H N e (bridgeFace i) k=
      nominalHeight P K N e (bridgeFace i) k) (a : Fin 3) :
    nominalCorners P H nu O N e (bridgeFace i) a=nominalCorners P K nu O N e (bridgeFace i) a := by
  let L := layoutOf P N e
  have hG : capG P H N L (bridgeFace i)=capG P K N L (bridgeFace i) :=
    gradient_eq_of_corners (lP P N L) (lH H N L) (lH K N L) (lface L (bridgeFace i)) h
  have hS (p : Q2) : capS P H N L (bridgeFace i) p=capS P K N L (bridgeFace i) p := by
    simp only [capS,hG]
  dsimp only [L] at hS
  change valueOf P H nu O N e (bridgeFace i) a.val=valueOf P K nu O N e (bridgeFace i) a.val
  simp only [valueOf,bridge_nominal_coeff P H N hN e hd nu O i hi,
    bridge_nominal_coeff P K N hN e hd nu O i hi,Option.getD_some,fieldAt,hS]

#print axioms bridge_run_unique
#print axioms bridge_value_congr
end ConvexUnfolding.SectionK.ReliefPackets
