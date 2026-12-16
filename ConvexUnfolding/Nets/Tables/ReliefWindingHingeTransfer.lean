module
public import ConvexUnfolding.Nets.Tables.ReliefWindingPathProjection
public import ConvexUnfolding.Nets.TheoremT.ExteriorHingeEndpoint

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every decoded retained hinge has the certified winding increment
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000

abbrev CheckedChanges : Prop := ∀ (x j l w b : Nat) (hx : x<2697) (hport : isPortB (E0 x)=false)
    (hu : j=6 ↔ (I0 x).1<561) (hv : l=6 ↔ (I0 x).2<561)
    (hc : (j=6 ∧ l=6) ∨ (j<6 ∧ j=l) ∨ (j=6 ∧ l<6 ∧ E0 x=rimEdge l))
    (hw : w=(E0 x).1 ∨ w=(E0 x).2) (hb : b<4),
    change (slope j (I0 x).1 b) (slope l (I0 x).2 b) (placedPoint j w) =
      addTriple (subTriple (potential l (I0 x).2 b) (potential j (I0 x).1 b))
        (correction (1797*j+(I0 x).1) (1797*l+(I0 x).2) b)

theorem transfer_basis_steps {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) (changes : CheckedChanges)
    (slopes : ∀ b, b<4 → ∀ q, q<1797 → capG P (templateLift N (basicHeight b)) N (layoutOf P N e) q=slope (s q) q b) : basisStepLaw P N e s := by
  intro h hm b hb
  obtain ⟨x,hx,_,hn,rfl,casesH⟩ := retained_sheet_cases P N e hd s (fun f hf => ⟨(hs f hf).1,(hs f hf).2.1⟩) h hm
  let f := (I0 x).1
  let g := (I0 x).2
  let h := (f,g,X1H.hingeLab N e (layoutOf P N e) x)
  have hmem : h∈selectedHinges N e (layoutOf P N e) := hm
  obtain ⟨hf,hg⟩ := selectedHinges_faces N e _ h hmem
  change f<1797 at hf
  change g<1797 at hg
  obtain ⟨k,l,w,hw,ek,el,pt,_⟩ := original_hinge_corners P N e hd x hx hn hm h.2.2.1 (Or.inl rfl)
  have key : (s f).val=6 ∧ (s g).val=6 ∨ (s f).val<6 ∧ (s f).val=(s g).val ∨
      (s f).val=6 ∧ (s g).val<6 ∧ E0 x=rimEdge (s g).val := by
    rcases casesH with u|⟨u,v⟩|r
    · exact Or.inl u
    · exact Or.inr (Or.inl ⟨u,congrArg Fin.val v⟩)
    · exact Or.inr (Or.inr r)
  have hc := changes x (s f) (s g) w b hx hn (hs f hf).1 (hs g hg).1 key hw hb
  have bound : w<901 := ek ▸ slot_label_bound (face_slot (s f) f hf (hs f hf).1 k)
  have eqpt : lP P N (layoutOf P N e) h.2.2.1=placedPoint (s f) w := by
    rw [pt,(hs f hf).2.2 k,ek]
    exact (relative_image (s f) w bound).symm
  have eq := basis_hinge P N e hN hP hd b h hmem
  change basisPair P N e b g=addTriple (basisPair P N e b f)
    (change (capG P (templateLift N (basicHeight b)) N (layoutOf P N e) f)
      (capG P (templateLift N (basicHeight b)) N (layoutOf P N e) g) (lP P N (layoutOf P N e) h.2.2.1)) at eq
  rw [slopes b hb f hf,slopes b hb g hg,eqpt] at eq
  exact eq.trans (congrArg (addTriple (basisPair P N e b f)) hc)

#print axioms transfer_basis_steps
end ConvexUnfolding.SectionK.ReliefPackets.Winding
