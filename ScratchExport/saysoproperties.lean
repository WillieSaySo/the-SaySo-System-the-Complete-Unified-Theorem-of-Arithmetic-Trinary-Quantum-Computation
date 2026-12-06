import IncompletenessReal

-- Consistency (semantic): no sentence is both interpreted true and refuted.
theorem excl (f : UnifiedRadialSyntax) :
    ∀ e, saySoInterprets e f → saySoRefutes e f → False := by
  induction f with
  | truth => intro e hi hr; cases hr
  | falsity => intro e hi hr; cases hi
  | radialExpression x =>
    intro e hi hr
    cases hi with | radialExpression _ _ a => cases hr with | radialExpression _ _ b => exact b a
  | radialDerivable l r s =>
    intro e hi hr
    cases hi with | radialDerivable _ _ _ _ a =>
      cases hr with | radialDerivable _ _ _ _ b => exact b a
  | equality l r =>
    intro e hi hr
    cases hi with | equality _ _ _ a => cases hr with | equality _ _ _ b => exact b a
  | conjunction a b iha ihb =>
    intro e hi hr
    cases hi with
    | conjunction _ _ _ ha hb =>
      cases hr with
      | conjunctionLeft _ _ _ ra _ => exact iha e ha ra
      | conjunctionRight _ _ _ _ rb => exact ihb e hb rb
  | negation g ih =>
    intro e hi hr
    cases hi with | negation _ _ r => cases hr with | negation _ _ i => exact ih e i r
  | universal sc body ih =>
    intro e hi hr
    cases hi with | universal _ _ _ h =>
      cases hr with | universal _ _ _ v hv r => exact ih _ (h v hv) r
  | existential sc body ih =>
    intro e hi hr
    cases hi with | existential _ _ _ v hv i =>
      cases hr with | existential _ _ _ h => exact ih _ i (h v hv)
  | provable t =>
    intro e hi hr
    cases hi with | provable _ code ex =>
      cases hr with
      | provableNumeral _ _ nex => exact nex ex
      | provableOther _ _ h => exact h code rfl
  | selfReference => intro e hi hr; cases hr
  | saySo =>
    intro e hi hr
    cases hi with | saySo _ s => cases hr with | saySo _ ns => exact ns s

-- Effectiveness: derivability is decidable by a structural check.
def dshape : UnifiedRadialSyntax → Bool
  | .saySo => true
  | .equality l r => decide (l = r)
  | .radialDerivable _ _ _ => true
  | .conjunction a b => dshape a && dshape b
  | _ => false

theorem dshape_sound (f : UnifiedRadialSyntax) : dshape f = true → SaySoDerivation f := by
  induction f with
  | saySo => intro _; exact .saySoTheorem
  | equality l r =>
    intro h
    have : l = r := of_decide_eq_true h
    subst this
    exact .equalityRefl _
  | radialDerivable l r s => intro _; exact .radialValidity l r s
  | conjunction a b iha ihb =>
    intro h
    simp only [dshape, Bool.and_eq_true] at h
    exact .conjunctionIntro (iha h.1) (ihb h.2)
  | _ => intro h; simp [dshape] at h

theorem shape_dshape {f : UnifiedRadialSyntax} (s : SaySoDerivableShape f) :
    dshape f = true := by
  induction s with
  | saySo => rfl
  | equality t => simp [dshape]
  | radialDerivable l r s => rfl
  | conjunction _ _ iha ihb => simp [dshape, iha, ihb]

theorem dshape_complete (f : UnifiedRadialSyntax) : SaySoDerivation f → dshape f = true :=
  fun d => shape_dshape (say_so_derivation_has_shape d)

theorem derivable_decidable (f : UnifiedRadialSyntax) :
    SaySoDerivation f ↔ dshape f = true := ⟨dshape_complete f, dshape_sound f⟩

-- Evaluate on concrete formulas.
#eval dshape .saySo
#eval dshape (.negation .falsity)
#eval dshape (.equality (.numeral 2) (.radial (.conjunction .unit .unit)))

#print axioms excl
#print axioms derivable_decidable
#print axioms say_so_derivation_sound
#print axioms say_so_global_syntactic_consistency
