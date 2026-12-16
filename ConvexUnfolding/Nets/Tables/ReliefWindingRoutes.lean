module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootUpperReach
public import ConvexUnfolding.Nets.TheoremT.ExteriorHingeSheets
public import ConvexUnfolding.Nets.TheoremT.ExteriorReach
public import ConvexUnfolding.Nets.Tables.ReliefCoarseWalk

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Simple decoded paths confined to the target sheet and the upper sheet
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ReliefWalk

abbrev ChartLaws (N : Nat) (e : W) (s : Nat → Fin 7) := ∀ f, f<1797 →
  ((s f).val=6 ↔ f<561) ∧ ((s f).val<6 → OnLowerSheet N e f (s f).val)

def allowed (j u : Nat) : Prop := u=6 ∨ u=j
def routeEdge (P : Nat → Q2) (N : Nat) (e : W) (s : Nat → Fin 7) (j f g : Nat) : Prop :=
  f<1797 ∧ g<1797 ∧ allowed j (s f) ∧ allowed j (s g) ∧ ModelAdj P N e f g

private def originalRim : Nat → Nat | 0 => 46 | 1 => 113 | 2 => 184 | 3 => 229 | 4 => 276 | _ => 47
private theorem rim_check : ∀ a : Fin 6, let x := originalRim a
    x<2697 ∧ E0 x=rimEdge a ∧ isPortB (E0 x)=false ∧ (I0 x).1<561 := by decide +kernel

theorem upper_route (P : Nat → Q2) (N : Nat) (e : W) (hN : 0<N) (hd : decode N e=true)
    (s : Nat → Fin 7) (hs : ChartLaws N e s) (j f : Nat) (hf : f<561) :
    ∃ c, c<3 ∧ Reach (routeEdge P N e s j) (bridgeFace c) f := by
  obtain ⟨c,hc,path⟩ := upper_port_reach_beforeD2 N hN e ((decode_iff_beforeD2 N e).mp hd).1 f hf
  refine ⟨c,hc,reach_mono ?_ path⟩
  intro a b he
  obtain ⟨x,hx,hb,hn,ha,hg,jo⟩ := upper_selected_witness N e a b he
  have step : ModelAdj P N e a b := ⟨_,selectedHinges_of_index N e _ x hx hb hn,jo⟩
  have hab : a<561 ∧ b<561 := by rcases jo with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  exact ⟨by omega,by omega,Or.inl ((hs a (by omega)).1.mpr hab.1),
    Or.inl ((hs b (by omega)).1.mpr hab.2),step⟩

private theorem lower_edge (P : Nat → Q2) (N : Nat) (e : W) (a b : Nat)
    (h : Adj (selEdges N e lowerV) a b) : 561≤a ∧ a<1797 ∧ 561≤b ∧ b<1797 ∧ ModelAdj P N e a b := by
  have one (a b : Nat) (hm : (a,b)∈selEdges N e lowerV) :
      561≤a ∧ a<1797 ∧ 561≤b ∧ b<1797 ∧ ModelAdj P N e a b := by
    obtain ⟨x,hx,hb,hn,_,eq,ha,hg⟩ := sel_nonport N e lowerV (a,b) hm
    simp only [lowerV,Bool.and_eq_true,decide_eq_true_eq] at ha hg
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    change a=(I0 x).1 at e1
    change b=(I0 x).2 at e2
    subst a; subst b
    exact ⟨ha.1,ha.2,hg.1,hg.2,_,selectedHinges_of_index N e _ x hx hb hn,Or.inl ⟨rfl,rfl⟩⟩
  rcases h with h|h
  · exact one _ _ h
  · obtain ⟨hb,hb',ha,ha',w,hw,jo⟩ := one _ _ h
    exact ⟨ha,ha',hb,hb',w,hw,joins_symm jo⟩

private theorem lower_route (P : Nat → Q2) (N : Nat) (e : W) (hd : decode N e=true)
    (s : Nat → Fin 7) (hs : ChartLaws N e s) (j f g : Nat) (start : (s f).val=j)
    (hpath : Reach (Adj (selEdges N e lowerV)) f g) :
    Reach (routeEdge P N e s j) f g ∧ (s g).val=j := by
  induction hpath with
  | refl => exact ⟨.refl,start⟩
  | @step a b _ he ih =>
    obtain ⟨ha,haf,hb,hbf,hm⟩ := lower_edge P N e a b he
    have shlow (w : Nat) (hw : w<1797) (hl : 561≤w) : OnLowerSheet N e w (s w).val := by
      have h := hs w hw
      have hk := (s w).isLt
      exact h.2 (by omega)
    have same := equal_sheets_of_path N e hd a b _ _ (shlow a haf ha) (shlow b hbf hb) (.step .refl he)
    have endSheet := same.symm.trans ih.2
    exact ⟨.step ih.1 ⟨haf,hbf,Or.inr ih.2,Or.inr endSheet,hm⟩,endSheet⟩

theorem decoded_chart_route (P : Nat → Q2) (N : Nat) (e : W) (hN : 0<N) (hd : decode N e=true)
    (s : Nat → Fin 7) (hs : ChartLaws N e s) (f : Nat) (hf : f<1797) :
    ∃ c, c<3 ∧ Reach (routeEdge P N e s (s f)) (bridgeFace c) f := by
  by_cases hu : f<561
  · exact upper_route P N e hN hd s hs _ f hu
  have hj : (s f).val<6 := by have := (s f).isLt; have := (hs f hf).1; omega
  let k : Fin 6 := ⟨(s f).val,hj⟩
  let x := originalRim k
  obtain ⟨hx,he,hn,hub⟩ := rim_check k
  change (I0 x).1<561 at hub
  have hrl := X1H.lowerRim_low N k hj
  have low := (hs f hf).2 hj
  have tail := lower_sheet_path N e hd f k low
  have sRim : (s (lowerRim N k)).val=k.val := by
    have hr := hs _ hrl.2
    have hk := (s (lowerRim N k)).isLt
    exact sheet_of_rim_face N e hd _ _ hj (hr.2 (by omega))
  have rev := reach_symm (fun a b (h : Adj (selEdges N e lowerV) a b) => Or.comm.mp h) tail
  have last := (lower_route P N e hd s hs k _ _ sRim rev).1
  have hreq : rimEdge k∈required0 := List.mem_append_right _ (List.mem_map.mpr ⟨k.val,List.mem_range.mpr hj,rfl⟩)
  have hbit := List.all_eq_true.mp (beforeD2_required ((decode_iff_beforeD2 N e).mp hd).1) _ hreq
  change bit e (rimIdx N k)=true at hbit
  rw [rimIdx_of N k x hx he] at hbit
  obtain ⟨c,hc,init⟩ := upper_route P N e hN hd s hs k (I0 x).1 hub
  have link : ModelAdj P N e (I0 x).1 (I0 x).2 :=
    ⟨_,selectedHinges_of_index _ _ _ _ hx hbit hn,Or.inl ⟨rfl,rfl⟩⟩
  have eq := X1H.lowerRim_of N x k hx hn he
  rw [eq] at sRim hrl last
  have next : routeEdge P N e s k (I0 x).1 (I0 x).2 :=
    ⟨by omega,hrl.2,Or.inl ((hs _ (by omega)).1.mpr hub),Or.inr sRim,link⟩
  exact ⟨c,hc,reach_trans (.step init next) last⟩

def faceId (s : Nat → Fin 7) (f : Nat) := 1797*(s f).val+f
def placedAdj (P : Nat → Q2) (N : Nat) (e : W) (s : Nat → Fin 7) (j a b : Nat) : Prop :=
  ∃ f g, a=faceId s f ∧ b=faceId s g ∧ routeEdge P N e s j f g

theorem trail_on_sheets (P : Nat → Q2) (N : Nat) (e : W) (hN : 0<N) (hd : decode N e=true)
    (s : Nat → Fin 7) (hs : ChartLaws N e s) (f : Nat) (hf : f<1797) :
    ∃ c es, c<3 ∧ Trail (placedAdj P N e s (s f)) (faceId s (bridgeFace c)) (faceId s f) es := by
  obtain ⟨c,hc,path⟩ := decoded_chart_route P N e hN hd s hs f hf
  have placed := reach_image (T:=placedAdj P N e s (s f)) (faceId s)
    (fun u v h => Or.inl ⟨u,v,rfl,rfl,h⟩) path
  obtain ⟨es,ht⟩ := trail_of_reach placed
  exact ⟨c,es,hc,ht⟩

#print axioms decoded_chart_route
#print axioms trail_on_sheets
end ConvexUnfolding.SectionK.ReliefPackets.Winding
