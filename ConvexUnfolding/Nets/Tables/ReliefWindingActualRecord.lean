module
public import ConvexUnfolding.Nets.Tables.ReliefWindingPathProjection
public import ConvexUnfolding.Nets.Tables.ReliefWindingLinear

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The bounded winding record represents the physical contact response
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ReliefWalk
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds

set_option maxRecDepth 12000

def difference (xs ys : List Edge) (i : Nat) : Int := coefficient xs i-coefficient ys i

theorem off_both {P N e s j l u v f g xs ys}
    (tx : Trail (placedAdj P N e s j) u f xs) (ty : Trail (placedAdj P N e s l) v g ys)
    (i : Nat) (hi : i<29) (ho : i∉termsOn j l) : difference xs ys i=0 := by
  have ns : ¬(turnSheet[i]?.getD 7=6 ∨ turnSheet[i]?.getD 7=j ∨ turnSheet[i]?.getD 7=l) := fun h =>
    ho (List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true (by simpa only [FastTable.ag_array] using h)⟩)
  have hj : ¬allowed j (turnSheet[i]?.getD 7) := fun h => ns (h.imp_right Or.inl)
  have hl : ¬allowed l (turnSheet[i]?.getD 7) := fun h => ns (h.imp_right Or.inr)
  unfold difference
  rw [coefficient_off_sheet tx i hi hj,coefficient_off_sheet ty i hi hl,Int.sub_self]

theorem actual_basis_record {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) (law : basisStepLaw P N e s)
    (slopes : ∀ b, b<4 → ∀ q, q<1797 → capG P (templateLift N (basicHeight b)) N (layoutOf P N e) q=slope (s q) q b)
    (f g c l : Nat) (hf : f<1797) (hg : g<1797) (hc : c<3) (hl : l<3) (xs ys : List Edge)
    (tx : Trail (placedAdj P N e s (s f)) (faceId s (bridgeFace c)) (faceId s f) xs)
    (ty : Trail (placedAdj P N e s (s g)) (faceId s (bridgeFace l)) (faceId s g) ys)
    (r : Row) (ha : r.1<3) (hb : r.2.1<3) (pt : Q2)
    (pf : tableCorner P N e f ⟨r.1,ha⟩=pt) (pg : tableCorner P N e g ⟨r.2.1,hb⟩=pt) :
    let R := fun F => rowValue P (templateLift N F) nuC circumC N e f g r
    projected (fun b => -basisResponse R b)=recordValue (s f) f c (s g) g l pt r.2.2 (difference xs ys) := by
  intro R
  apply record_of_basis _ _ _ _ _ _ _ _ _ _ (off_both tx ty)
  intro b h4
  have xf := trail_kinematics hN hP hd hs law b h4 (slopes b h4) r.2.2 pt f c hf hc _ pf xs tx
  have yg := trail_kinematics hN hP hd hs law b h4 (slopes b h4) r.2.2 pt g l hg hl _ pg ys ty
  have det_sub (a b d : Q2) : det2 d (sub2 a b)=det2 d a-det2 d b := by dsimp only [det2,sub2]; grind
  have basis := basis_row P N e f g r b
  change basisResponse R b=_ at basis
  rw [basis,det_sub,xf,yg,det_sub]
  let G := fun i => killProjection r.2.2 pt (generator i b)
  let X := fun i => (coefficient xs i:Rat)*G i
  let Y := fun i => (coefficient ys i:Rat)*G i
  have parts : psum 29 (fun i => (difference xs ys i:Rat)*G i)=psum 29 X-psum 29 Y := by
    rw [psum_add' 29 X (fun i => (-1)*Y i) (fun i => (difference xs ys i:Rat)*G i)
      (fun i => by simp only [X,Y,difference,Rat.intCast_sub]; grind),psum_mul]; grind
  change _=det2 _ _-det2 _ _+psum 29 (fun i => (difference xs ys i:Rat)*G i)
  rw [parts]
  change -((det2 _ _+psum 29 Y)-(det2 _ _+psum 29 X))=_
  grind

theorem actual_record_error {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) (law : basisStepLaw P N e s)
    (slopes : ∀ b, b<4 → ∀ q, q<1797 → capG P (templateLift N (basicHeight b)) N (layoutOf P N e) q=slope (s q) q b)
    (f g c l : Nat) (hf : f<1797) (hg : g<1797) (hc : c<3) (hl : l<3) (xs ys : List Edge)
    (tx : Trail (placedAdj P N e s (s f)) (faceId s (bridgeFace c)) (faceId s f) xs)
    (ty : Trail (placedAdj P N e s (s g)) (faceId s (bridgeFace l)) (faceId s g) ys)
    (r : Row) (hr : IsRow P N e f g r) (ha : r.1<3) (hb : r.2.1<3) (pt : Q2)
    (pf : tableCorner P N e f ⟨r.1,ha⟩=pt) (pg : tableCorner P N e g ⟨r.2.1,hb⟩=pt)
    (T : Nat) (hT : 1≤T) (z : Rat) (box : Box (scale2 z r.2.2) 1) :
    let v := recordValue (s f) f c (s g) g l pt (scale2 z r.2.2) (difference xs ys)
    let yh := rowValue P (templateLift N (selectedCoarse T)) nuC circumC N e f g (scaleRow z r)
    Bounded (v.1+v.2/(T:Rat)+yh) (radius 1000*(1/(T:Rat))) := by
  intro v yh
  let R := fun F => rowValue P (templateLift N F) nuC circumC N e f g (scaleRow z r)
  have eq := actual_basis_record hN hP hd hs law slopes f g c l hf hg hc hl xs ys tx ty (scaleRow z r) ha hb pt pf pg
  change projected (fun b => -basisResponse R b)=v at eq
  rw [projected_neg] at eq
  have bound := scaled_model_error P N hN e hP hd T hT f g hf hg r hr ha hb z box
  change Bounded ((projected (basisResponse R)).1+(projected (basisResponse R)).2/(T:Rat)-yh) _ at bound
  rw [←eq]
  dsimp only [scale2,Bounded] at bound ⊢
  simp only [Rat.div_def] at bound ⊢
  grind

#print axioms actual_basis_record
#print axioms actual_record_error
end ConvexUnfolding.SectionK.ReliefPackets.Winding
