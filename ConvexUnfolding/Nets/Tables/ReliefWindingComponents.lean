module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRoutes
public import ConvexUnfolding.Nets.Tables.ReliefWindingCounts
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProjection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Accompanying sheet and component bounds for the signed walk
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ReliefWalk

theorem faceId_mod (s : Nat → Fin 7) (f : Nat) (hf : f<1797) : faceId s f%1797=f := by
  unfold faceId; omega

theorem faceId_div (s : Nat → Fin 7) (f : Nat) (hf : f<1797) : faceId s f/1797=(s f).val := by
  unfold faceId; omega

theorem model_component (P : Nat → Q2) (N : Nat) (e : W) (hd : decode N e=true)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (hm : ModelAdj P N e f g) :
    inBOf N e f=inBOf N e g := by
  obtain ⟨w,hw,jo⟩ := hm
  obtain ⟨x,hx,hb,hn,rfl⟩ := mem_selectedHinges N e _ w hw
  apply inBOf_path N e hd f g hf hg
  apply Reach.step Reach.refl
  rcases jo with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (sel_of N e _ x hx hb hn (X1H.isPortIdx_of_nonport N x hn) (decide_eq_true hf) (decide_eq_true hg))
  · exact Or.inr (sel_of N e _ x hx hb hn (X1H.isPortIdx_of_nonport N x hn) (decide_eq_true hg) (decide_eq_true hf))

def component (N : Nat) (e : W) (v : Nat) := inBOf N e (v%1797)

theorem component_trail {P N e s j a b xs} (hd : decode N e=true)
    (h : Trail (placedAdj P N e s j) a b xs) :
    Trail (fun u v => component N e u=component N e v) a b xs := by
  induction h with
  | start => exact .start
  | step h hadj hf ih =>
    obtain ⟨f,g,rfl,rfl,hu,hv,_,_,hm⟩ := hadj
    apply Trail.step ih _ hf
    simpa only [component,faceId_mod s f hu,faceId_mod s g hv] using model_component P N e hd f g hu hv hm

theorem component_coefficients {P N e s j k a b f g xs ys} (hd : decode N e=true)
    (hx : Trail (placedAdj P N e s j) a f xs) (hy : Trail (placedAdj P N e s k) b g ys)
    (hne : component N e f≠component N e g) (i : Nat) (hi : i<29) :
    let w := coefficient xs i-coefficient ys i
    let n : Int := ((turnBound[i]?.getD 0 : Nat):Int);
    -n≤w ∧ w≤n := by
  have hn := disjoint_trails (component_trail hd hy) (component_trail hd hx) (component N e)
    (fun _ _ h => h) (Ne.symm hne)
  simpa only [coefficient_reverse] using coefficient_bound _ hn i hi

private theorem support_sheets : (List.range 29).all (fun i => (positive i).all fun x =>
    let s := turnSheet[i]?.getD 7
    decide (x.1/1797=s ∧ x.2/1797=s))=true := by decide +kernel

theorem coefficient_off_sheet {P N e s j a b xs} (hx : Trail (placedAdj P N e s j) a b xs)
    (i : Nat) (hi : i<29) (ho : ¬allowed j (turnSheet[i]?.getD 7)) : coefficient xs i=0 := by
  have hh := List.all_eq_true.mp support_sheets i (List.mem_range.mpr hi)
  induction hx with
  | start => exact coefficient_nil _
  | @step u v xs tr hadj fresh ih =>
    obtain ⟨f,g,rfl,rfl,hf,hg,haf,hag,_⟩ := hadj
    have hpos : (faceId s f,faceId s g)∉positive i := by
      intro hh'
      have h1 := (of_decide_eq_true (List.all_eq_true.mp hh _ hh')).1
      exact ho (h1 ▸ (faceId_div s f hf).symm ▸ haf)
    have hneg : (faceId s f,faceId s g)∉negative i := by
      intro hh'
      have h1 := (of_decide_eq_true (List.all_eq_true.mp hh _ ((negative_iff _ _).mp hh'))).1
      change faceId s g/1797=_ at h1
      exact ho (h1 ▸ (faceId_div s g hg).symm ▸ hag)
    simp only [coefficient_cons,signOf,hpos,hneg,if_false,ih,Int.sub_self,Int.add_zero]

#print axioms component_coefficients
#print axioms coefficient_off_sheet
end ConvexUnfolding.SectionK.ReliefPackets.Winding
