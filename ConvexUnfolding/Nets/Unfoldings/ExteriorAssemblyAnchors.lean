module
public import ConvexUnfolding.Nets.TheoremT.ExteriorX1Structural
public import ConvexUnfolding.Nets.Unfoldings.AssemblyDecode

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# X1's assembly bit in the graph restored for X2

Restoring the three port faces and the first source hinge joins ports one
and two. Port zero remains in the other assembly. For each exterior face
its X1 component and its restored-graph path come from the same decoded
path to a port.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.AssemblyFaces
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.CanB ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.Development.AssemblyGraph
noncomputable section

theorem projected_inner (N : Nat) (e : W) (u v : Nat)
    (h : InnerAdj 2697 (extEnds 1) (port 1) e u v) : Adj (selEdges N e allV) (u-3) (v-3) := by
  obtain ⟨x,hx,hbit,hport,hj⟩ := h
  have hnp := nonport_of_ne 1 x hx hport
  have hm : I0 x∈selEdges N e allV := by
    rw [X1H.selEdges_all]
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hx,by simp [hbit,hnp]⟩,rfl⟩
  rw [extEnds_nonport 1 x hx hnp] at hj
  rcases hj with ⟨h0,h1⟩|⟨h0,h1⟩
  · left; rw [←h0,←h1]; simpa using hm
  · right; rw [←h0,←h1]; simpa using hm

theorem port_flag (N : Nat) (hN : 0<N) (e : W) (hd : decode N e=true)
    (q c : Nat) (hq : q<1797) (hc : c<3)
    (path : Reach (Adj (selEdges N e allV)) (bridgeFace c) q) :
    inBOf N e q=decide (c=0) := by
  let es := selEdges N e allV
  let parts := (ufTreeParts 1797 allList es).getD []
  obtain ⟨hlen,hsep⟩ := ExteriorX1.decoded_parts N hN e hd
  change parts.length=3 at hlen
  change (partIdx parts q==partIdx parts (bridgeFace 0))=decide (c=0)
  have c_lt : bridgeFace c<1797 := Nat.lt_trans (port_faces_upper c hc) (by decide)
  have mem (n : Nat) (hn : n<1797) : n∈allList := List.mem_filter.mpr ⟨List.mem_range.mpr hn,decide_eq_true hn⟩
  have hb := X1H.sel_bounds N e allV (fun q h => by simpa only [allV,decide_eq_true_eq] using h)
  have eq : partIdx parts (bridgeFace c)=partIdx parts q := by
    cases hrun : ufRun (List.range 1797) es with
    | none => simp [parts,ufTreeParts,hrun] at hlen
    | some rep =>
      simp only [parts,ufTreeParts,hrun,Option.map_some,Option.getD_some]
      apply (partIdx_eq_iff allList rep _ _ (mem _ c_lt) (mem _ hq)).mpr
      exact ((uf_some_inv 1797 es (fun p hp => ⟨(hb p hp).1,(hb p hp).2.1⟩) rep hrun).2 _ _ c_lt hq).mpr path
  rw [←eq]
  by_cases he : c=0
  · subst c; simp
  · simp only [he,decide_false,beq_eq_false_iff_ne]
    exact hsep c 0 hc (by decide) he

theorem exterior_anchor (N : Nat) (hN : 0<N) (e : W) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    Reach (Adj (localPairs e)) (if inBOf N e q then 2 else 0) (q+3) := by
  have hd' : decode 1 e=true := by rwa [decode_indep N hN] at hd
  obtain ⟨_,hports,_,comp,_,_,hreach⟩ := decode_sound 1 (by decide) e hd'
  obtain ⟨hc,path⟩ := hreach (q+3) (by omega) (by omega)
  let c := comp (q+3)
  have houter : portOuter 1 c=bridgeFace c+3 := portOuter_eq 1 (by decide) c hc
  have image := reach_image (fun v => v-3) (fun a b h => Or.inl (projected_inner N e a b h)) path
  rw [houter] at image
  simp only [Nat.add_sub_cancel] at image
  have hflag := port_flag N hN e hd q c hq hc image
  have hp := (frame_incidence 1 (by decide)).1 c hc
  have ret := reach_single (selected_adjacency e (port 1 c) (portFace 1 c) (portOuter 1 c) hp.1 (hports c hc) hp.2.1)
  have fixed : Reach (Adj (localPairs e)) (if c=0 then 2 else 0) (portOuter 1 c) := by
    have cases3 : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases cases3 with he|he|he <;> rw [he] at ret ⊢
    · simpa [portFace] using ret
    · have ret' : Reach (Adj (localPairs e)) 1 (portOuter 1 1) := by simpa [portFace] using ret
      exact reach_trans (reach_single (hinge_adjacency e)) ret'
    · simpa [portFace] using ret
  have anchor : (if inBOf N e q then 2 else 0)=(if c=0 then 2 else 0) := by
    by_cases hz : c=0 <;> simp [hflag,hz]
  rw [anchor]
  apply reach_trans fixed
  apply reach_mono (fun a b h => ?_) path
  obtain ⟨i,hi,hb,_,h⟩ := h
  exact selected_adjacency e i a b hi hb h

#print axioms exterior_anchor
end
end ConvexUnfolding.SectionK.AssemblyFaces
