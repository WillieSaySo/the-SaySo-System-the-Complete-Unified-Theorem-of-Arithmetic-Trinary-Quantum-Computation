import IncompletenessReal

theorem truth_true (e : Nat → Neutral) : saySoInterprets e .truth := .truth e

theorem truth_not_prov : ¬ PROVSaySo .truth := by
  intro h
  have s := say_so_derivation_has_shape h.1
  nomatch s

theorem notfalsity_true (e : Nat → Neutral) : saySoInterprets e (.negation .falsity) :=
  .negation e _ (.falsity e)

theorem notfalsity_not_prov : ¬ PROVSaySo (.negation .falsity) := by
  intro h
  exact say_so_derivable_shape_is_not_negation _ (say_so_derivation_has_shape h.1)

theorem eq_not_prov :
    ¬ PROVSaySo (.equality (.numeral 2) (.radial (.conjunction .unit .unit))) := by
  intro h
  have s := say_so_derivation_has_shape h.1
  nomatch s

theorem eq2_true (e : Nat → Neutral) :
    saySoInterprets e (.equality (.numeral 2) (.radial (.conjunction .unit .unit))) :=
  .equality e _ _ (Or.inl rfl)

theorem prov11_true (e : Nat → Neutral) :
    saySoInterprets e (.provable (.numeral 11)) :=
  .provable e 11 ⟨.saySo, rfl, PROVSaySo_say_so⟩

theorem prov11_not_prov : ¬ PROVSaySo (.provable (.numeral 11)) := by
  intro h
  have s := say_so_derivation_has_shape h.1
  nomatch s

theorem truth_iff_prov_fails :
    ¬ (∀ (f : UnifiedRadialSyntax) (e : Nat → Neutral), saySoInterprets e f ↔ PROVSaySo f) :=
  fun H => truth_not_prov ((H .truth (fun _ => 0)).1 (truth_true _))

#print axioms truth_iff_prov_fails
#print axioms eq_not_prov
#print axioms prov11_not_prov
