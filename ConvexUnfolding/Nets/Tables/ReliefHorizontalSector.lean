module
public import ConvexUnfolding.Nets.Tables.ReliefWindingComponents
public import ConvexUnfolding.Nets.Tables.ReliefCaseRoots

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The source-one sector of the upper chart
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.ReliefWalk
open ConvexUnfolding.SectionK.AssemblyFaces ConvexUnfolding.SectionK.ExteriorRootRows

def upperId (f : Nat) := 1797*6+f
def InSector (v : Nat) : Prop := upperId 140≤v ∧ v≤upperId 280

def sectorIncidence (x : Nat) : Bool :=
  let p := lk 64 CI (0,0) x
  decide ((141≤p.1 ∧ p.1≤280 ∧ p.2<561 → 140≤p.2 ∧ p.2≤281) ∧
          (141≤p.2 ∧ p.2≤280 ∧ p.1<561 → 140≤p.1 ∧ p.1≤281))

set_option maxRecDepth 9000 in
theorem sector_boundary_checked : (List.range 2697).all sectorIncidence=true := by decide +kernel

theorem sector_neighbour (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat) (hf : f<561)
    (hgl : 141≤g) (hgu : g≤280) (h : ModelAdj P N e f g) : 140≤f ∧ f≤281 := by
  obtain ⟨w,hw,hj⟩ := h
  obtain ⟨x,hx,_,_,rfl⟩ := mem_selectedHinges N e _ w hw
  have ok := List.all_eq_true.mp sector_boundary_checked x (List.mem_range.mpr hx)
  unfold sectorIncidence at ok
  rw [lkI] at ok
  have hh := of_decide_eq_true ok
  rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hh.2 ⟨hgl,hgu,hf⟩
  · exact hh.1 ⟨hgl,hgu,hf⟩

theorem upper_zero_one_flags (N : Nat) (hN : 0<N) (e : W) (hd : decode N e=true) :
    inBOf N e 140=true ∧ inBOf N e 281=false := by
  constructor
  · have h := port_flag N hN e hd (bridgeFace 0) 0 (Nat.lt_trans (port_faces_upper 0 (by decide)) (by decide)) (by decide) .refl
    simpa only [bridge_numbers.1,decide_true] using h
  · have h := port_flag N hN e hd (bridgeFace 1) 1 (Nat.lt_trans (port_faces_upper 1 (by decide)) (by decide)) (by decide) .refl
    simpa only [bridge_numbers.2.1,show decide (1=0)=false by decide] using h

theorem sector_visited {P : Nat → Q2} {N : Nat} {e : W} {s : Nat → Fin 7}
    (hN : 0<N) (hd : decode N e=true) (hs : ChartLaws N e s)
    {v : Nat} {es : List Edge} (h : Trail (placedAdj P N e s 6) (upperId 140) v es)
    (hv : InSector v) : ∀ a∈visited (upperId 140) es, InSector a := by
  induction h with
  | start =>
    intro a ha
    exact (List.mem_singleton.mp ha) ▸ hv
  | @step a b es tr he fresh ih =>
    have comp := component_trail hd tr
    have eqflag := comp.same_component (component N e) (fun _ _ h => h) a tr.target_mem
    have flags := upper_zero_one_flags N hN e hd
    obtain ⟨f,g,rfl,rfl,hf,hg,hfs,hgs,adj⟩ := he
    have fs : (s f).val=6 := hfs.elim id id
    have gs : (s g).val=6 := hgs.elim id id
    have fu := (hs f hf).1.mp fs
    have gf : faceId s g=upperId g := by unfold faceId upperId; rw [gs]
    have ff : faceId s f=upperId f := by unfold faceId upperId; rw [fs]
    have gn : faceId s g≠upperId 140 := fun h => fresh (h ▸ List.mem_cons_self)
    have bounds : 141≤g ∧ g≤280 := by
      rw [gf] at gn hv
      unfold InSector upperId at hv
      unfold upperId at gn
      omega
    have fb := sector_neighbour P N e f g fu bounds.1 bounds.2 adj
    have flag : inBOf N e f=true := by
      change inBOf N e ((faceId s f)%1797)=inBOf N e ((upperId 140)%1797) at eqflag
      rwa [faceId_mod s f hf,show upperId 140%1797=140 by decide,flags.1] at eqflag
    have fn : f≠281 := fun eq => Bool.false_ne_true (flags.2.symm.trans (eq ▸ flag))
    have prev : InSector (faceId s f) := by rw [ff]; unfold InSector upperId; omega
    intro q hq
    change q∈upperId 140::(faceId s g)::es.map Prod.snd at hq
    rcases List.mem_cons.mp hq with eq|h'
    · subst q; exact ih prev _ List.mem_cons_self
    · rcases List.mem_cons.mp h' with eq|h''
      · exact eq ▸ hv
      · exact ih prev q (List.mem_cons_of_mem _ h'')

theorem generator_sector_checked : (List.range 29).all (fun i => (positive i).all fun v =>
    decide (upperId 140≤v.1 ∧ v.1≤upperId 280 ∧ upperId 140≤v.2 ∧ v.2≤upperId 280 → i=1))=true := by
  decide +kernel

theorem sector_coefficients {P : Nat → Q2} {N : Nat} {e : W} {s : Nat → Fin 7} (hN : 0<N)
    (hd : decode N e=true) (hs : ChartLaws N e s) {v : Nat} {es : List Edge}
    (tr : Trail (placedAdj P N e s 6) (upperId 140) v es) (hv : InSector v) :
    (-1≤coefficient es 1 ∧ coefficient es 1≤1) ∧
      ∀ i, i<29 → i≠1 → coefficient es i=0 := by
  have visited' := sector_visited hN hd hs tr hv
  constructor
  · have n : ((turnBound[1]?.getD 0:Nat):Int)=1 := by decide +kernel
    simpa only [n] using coefficient_bound es tr.nodup 1 (by decide)
  · intro i hi hn
    have checked := List.all_eq_true.mp generator_sector_checked i (List.mem_range.mpr hi)
    have avoid (x : Edge) (a : InSector x.1) (b : InSector x.2) : x∉positive i := by
      intro h
      exact hn ((of_decide_eq_true (List.all_eq_true.mp checked x h)) ⟨a.1,a.2,b.1,b.2⟩)
    have none (x : Edge) (hx : x∈es) : x∉positive i ∧ x∉negative i := by
      obtain ⟨_,ha,hb⟩ := tr.edge_ends x hx
      exact ⟨avoid _ (visited' _ ha) (visited' _ hb),fun hh => avoid (flip x) (visited' _ hb) (visited' _ ha)
        ((negative_iff x i).mp hh)⟩
    unfold coefficient signedCount countWithin
    have pos : es.filter (fun x => decide (x∈positive i))=[] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [(none x hx).1])
    have neg : es.filter (fun x => decide (x∈negative i))=[] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [(none x hx).2])
    rw [pos,neg]
    rfl

theorem sector_counts_on_route {P : Nat → Q2} {N : Nat} {e : W} {s : Nat → Fin 7}
    (hN : 0<N) (hd : decode N e=true) (hs : ChartLaws N e s) (g : Nat) (hgl : 140≤g) (hgu : g<281)
    {es : List Edge} (tr : Trail (placedAdj P N e s (s g)) (faceId s (bridgeFace 0)) (faceId s g) es) :
    (-1≤coefficient es 1 ∧ coefficient es 1≤1) ∧ ∀ i, i<29 → i≠1 → coefficient es i=0 := by
  have fg := (hs g (by omega)).1.mpr (by omega)
  have fr := (hs 140 (by decide)).1.mpr (by decide)
  have left : faceId s (bridgeFace 0)=upperId 140 := by rw [bridge_numbers.1]; unfold faceId upperId; rw [fr]
  have right : faceId s g=upperId g := by unfold faceId upperId; rw [fg]
  rw [fg,left,right] at tr
  apply sector_coefficients hN hd hs tr
  unfold InSector upperId
  omega

theorem trail_back_to_start {R : Nat → Nat → Prop} {r : Nat} {es : List Edge}
    (tr : Trail R r r es) : es=[] := by
  cases tr with
  | start => rfl
  | step prev he fresh => exact False.elim (fresh List.mem_cons_self)

#print axioms sector_counts_on_route
#print axioms sector_coefficients
end ConvexUnfolding.SectionK.ReliefPackets.Winding
