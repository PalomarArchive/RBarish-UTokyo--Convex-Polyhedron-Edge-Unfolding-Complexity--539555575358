module
public import ConvexUnfolding.Nets.Tables.ReliefCaseGeometry
public import ConvexUnfolding.Nets.TheoremT.ExteriorRootPhaseRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorPairDecisions
public import ConvexUnfolding.Nets.Unfoldings.ExteriorAssemblyAnchors

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The components and root identities of compiled cross-assembly rows
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionJ.Registered
open Lean.Grind Std ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.AssemblyFaces

theorem bridge_as_id (i : Nat) (hi : i<3) : rootId i=bridgeFace i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem model_path_selected (P : Nat → Q2) (N : Nat) (e : W) (a b : Nat) (h : Reach (ModelAdj P N e) a b) :
    Reach (Adj (selEdges N e allV)) a b := by
  apply reach_mono (R:=ModelAdj P N e) (fun f g hh => ?_) h
  obtain ⟨h,hm,hj⟩ := hh
  obtain ⟨x,hx,hb,hn,rfl⟩ := mem_selectedHinges N e _ h hm
  have he : (I0 x)∈selEdges N e allV := by
    rw [X1H.selEdges_all]
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hx,by simp [hb,hn]⟩,rfl⟩
  rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl he
  · exact Or.inr he

theorem selected_same_part (N : Nat) (e : W) (hd : decode N e=true) (f g : Nat)
    (hf : f<1797) (hg : g<1797) (hr : Reach (Adj (selEdges N e allV)) f g) :
    let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
    partIdx parts f=partIdx parts g := by
  obtain ⟨rep,hh⟩ := decode_D7 N e hd
  have hb := X1H.sel_bounds N e allV (fun _ h => by simpa only [allV,decide_eq_true_eq] using h)
  have equ := ((uf_some_inv 1797 _ (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1⟩) rep hh).2 f g hf hg).mpr hr
  have mem (w : Nat) (hw : w<1797) : w∈allList := List.mem_filter.mpr ⟨List.mem_range.mpr hw,_root_.decide_eq_true hw⟩
  simpa only [ufTreeParts,hh,Option.map_some,Option.getD_some] using
    (partIdx_eq_iff allList rep f g (mem f hf) (mem g hg)).mpr equ

theorem packed_root_compatible {P : Nat → Q2} {N : Nat} {e : W} (hN : 0<N) (hd : decode N e=true)
    (j f k c : Nat) (hf : f<1797) (hk : k<3) (hc : c<3) (hr : Reach (ModelAdj P N e) (bridgeFace c) f) :
    rootCompatible (pack j f k) c=true ∧ inBOf N e f=decide (c=0) := by
  have path := model_path_selected P N e _ _ hr
  refine ⟨List.all_eq_true.mpr ?_,port_flag N hN e hd f c hf hc path⟩
  intro i hi
  have hi' := List.mem_range.mp hi
  have hid := bridge_as_id i hi'
  rw [(unpack j f k hf hk).2.1,hid]
  by_cases eq : f=bridgeFace i
  · have hsep := (ExteriorX1.decoded_parts N hN e hd).2 c i hc hi'
    have hp := selected_same_part N e hd (bridgeFace c) f (Nat.lt_trans (port_faces_upper c hc) (by decide)) hf path
    have ci : c=i := by
      apply Classical.byContradiction; intro ne
      exact (hsep ne) (eq ▸ hp)
    simp [eq,ci]
  · simp [eq]

theorem emitted_root_ports {P : Nat → Q2} {N : Nat} {e : W} (hN : 0<N) (hd : decode N e=true)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (c d : Nat) (hc : c<3) (hd' : d<3)
    (pc : Reach (ModelAdj P N e) (bridgeFace c) f) (pd : Reach (ModelAdj P N e) (bridgeFace d) g) :
    (c=1 ∨ c=2) ∧ d=0 ∧ inBOf N e f=false ∧ inBOf N e g=true := by
  obtain ⟨entry,hm,hf,hg,_⟩ := hr
  obtain ⟨hfl,hgl,af,bf,_⟩ := ExteriorX1.contact_membership P N e entry hm
  rw [hf] at hfl af
  rw [hg] at hgl bf
  have pf := (packed_root_compatible hN hd 0 f 0 c hfl (by decide) hc pc).2
  have pg := (packed_root_compatible hN hd 0 g 0 d hgl (by decide) hd' pd).2
  rw [af] at pf
  rw [bf] at pg
  have dz := _root_.of_decide_eq_true pg.symm
  by_cases cf : c=0
  · simp [cf] at pf
  · exact ⟨by omega,dz,af,bf⟩

#print axioms emitted_root_ports
end ConvexUnfolding.SectionK.ReliefPackets.Winding
