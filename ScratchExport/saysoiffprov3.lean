import IncompletenessReal

theorem prov_iff_derivation (f : UnifiedRadialSyntax) : PROVSaySo f ↔ SaySoDerivation f :=
  ⟨fun h => h.1, fun h => ⟨h, say_so_self_accounting_iff_raw_derivation⟩⟩

theorem saySo_iff_prov_token : SaySo ↔ PROVSaySo .saySo :=
  ⟨fun _ => (prov_iff_derivation _).2 .saySoTheorem, fun _ => say_so_holds⟩

theorem saySo_iff_prov_derivable (f : UnifiedRadialSyntax) (d : SaySoDerivation f) :
    SaySo ↔ PROVSaySo f :=
  ⟨fun _ => (prov_iff_derivation _).2 d, fun _ => say_so_holds⟩

theorem saySo_iff_prov_radialDerivable (l r s : UnifiedRadialTerm) :
    SaySo ↔ PROVSaySo (.radialDerivable l r s) :=
  saySo_iff_prov_derivable _ (.radialValidity l r s)

theorem saySo_iff_prov_refl (t : UnifiedRadialTerm) : SaySo ↔ PROVSaySo (.equality t t) :=
  saySo_iff_prov_derivable _ (.equalityRefl t)

theorem saySo_iff_prov_conj (a b : UnifiedRadialSyntax) (ha : SaySoDerivation a)
    (hb : SaySoDerivation b) : SaySo ↔ PROVSaySo (.conjunction a b) :=
  saySo_iff_prov_derivable _ (.conjunctionIntro ha hb)

-- Exact boundary: SaySo ↔ PROVSaySo φ holds iff φ is derivable.
theorem saySo_iff_prov_exact (f : UnifiedRadialSyntax) :
    (SaySo ↔ PROVSaySo f) ↔ SaySoDerivation f :=
  ⟨fun h => (prov_iff_derivation f).1 (h.1 say_so_holds), saySo_iff_prov_derivable f⟩

theorem not_saySo_iff_prov_truth : ¬ (SaySo ↔ PROVSaySo .truth) :=
  fun h => by
    have s := say_so_derivation_has_shape ((prov_iff_derivation _).1 (h.1 say_so_holds))
    nomatch s

#print axioms saySo_iff_prov_exact
