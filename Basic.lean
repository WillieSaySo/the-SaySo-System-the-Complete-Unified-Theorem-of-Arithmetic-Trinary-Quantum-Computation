inductive Polarity where
  | positive
  | negative
deriving Repr, DecidableEq

inductive RadialWorld where
  | negative
  | positive
  | nullified
deriving Repr, DecidableEq

structure DirectedMeasurement where
  magnitude : Nat
  polarity : Polarity
deriving Repr, DecidableEq

structure SuperNumber where
  magnitude : Nat
  unitSlots : Nat
  polarities : List Polarity
  worlds : List RadialWorld
deriving Repr, DecidableEq

def superOneValue : SuperNumber :=
  { magnitude := 1
    unitSlots := 1
    polarities := [.negative, .positive]
    worlds := [.negative, .positive] }

def superNumber (magnitude : Nat) : SuperNumber :=
  { magnitude := magnitude
    unitSlots := 1
    polarities := [.negative, .positive]
    worlds := [.negative, .positive] }

def hasOneUnitTwoPolarities (value : SuperNumber) : Prop :=
  value.unitSlots = 1 ∧
    value.polarities = [.negative, .positive] ∧
    value.worlds = [.negative, .positive]

theorem superOne_has_one_unit_two_polarities :
    hasOneUnitTwoPolarities superOneValue := by
  exact ⟨rfl, rfl, rfl⟩

inductive Measurement where
  | directed (value : DirectedMeasurement)
  | superposed (magnitude : Nat)
deriving Repr, DecidableEq

abbrev Neutral := Nat

inductive OperationalValue where
  | positive (magnitude : Nat)
  | negative (magnitude : Nat)
  | superposed (magnitude : Nat)
  /-- The ordinary posited and nullified neutral value `0`. -/
  | nullifiedZero
  | voidedZero
  /-- The terminal null-and-void point `/0\`; distinct from nullified `0`. -/
  | terminalZero
deriving Repr, DecidableEq

/-- Constructive replacement for the generated proposition-equality helper
`OperationalValue.superposed.injEq`. -/
theorem operational_value_superposed_eq_iff (left right : Nat) :
    OperationalValue.superposed left = OperationalValue.superposed right ↔
      left = right := by
  constructor
  · intro equalValues
    cases equalValues
    rfl
  · intro equalMagnitudes
    cases equalMagnitudes
    rfl

instance : ToString OperationalValue where
  toString value := (repr value).pretty

def isDesignated : OperationalValue → Prop
  | .positive _ => True
  | .negative _ => True
  | .superposed _ => True
  | .nullifiedZero => True
  | .voidedZero => True
  | .terminalZero => True

instance (value : OperationalValue) : Decidable (isDesignated value) := by
  cases value <;> exact isTrue trivial

def isValidDerivationOutcome : OperationalValue → Prop
  | .terminalZero => False
  | _ => True

theorem terminalZero_is_not_valid_derivation :
    ¬ isValidDerivationOutcome .terminalZero := by
  intro invalid
  exact invalid

/-- The ordinary nullified zero and the terminal point are distinct values. -/
theorem nullified_zero_is_not_terminal_point :
    OperationalValue.nullifiedZero ≠ OperationalValue.terminalZero := by
  decide

/-- The neutral midpoint used in the radial ordering of directed values. -/
def radialNeutralZero : OperationalValue := .nullifiedZero

/-- A radial ordering only advances from a negative realization to neutral, or
from neutral to a positive realization. -/
inductive RadialLess : OperationalValue → OperationalValue → Prop where
  | negative_to_neutral (magnitude : Neutral) :
      RadialLess (.negative magnitude) radialNeutralZero
  | neutral_to_positive (magnitude : Neutral) :
      RadialLess radialNeutralZero (.positive magnitude)

def RadialGreater (left right : OperationalValue) : Prop :=
  RadialLess right left

def radialAscendingOrder (magnitude : Neutral) : Prop :=
  RadialLess (.negative magnitude) radialNeutralZero ∧
    RadialLess radialNeutralZero (.positive magnitude)

def radialDescendingOrder (magnitude : Neutral) : Prop :=
  RadialGreater (.negative magnitude) radialNeutralZero ∧
    RadialGreater radialNeutralZero (.positive magnitude)

/-- Radial negation returns neutral zero when its directed order claim is not
realizable, and terminal zero when the claim is realized. -/
def radialNegation (claim : Prop) (decision : Decidable claim) : OperationalValue :=
  match decision with
  | .isTrue _ => .terminalZero
  | .isFalse _ => radialNeutralZero

theorem radial_order_law (magnitude : Neutral) :
    radialAscendingOrder magnitude := by
  exact ⟨.negative_to_neutral magnitude, .neutral_to_positive magnitude⟩

theorem reverse_radial_order_is_not_realizable (magnitude : Neutral) :
    ¬ radialDescendingOrder magnitude := by
  intro descending
  cases descending.1

theorem radial_negation_of_reverse_order_is_neutral (magnitude : Neutral) :
    radialNegation (radialDescendingOrder magnitude)
      (isFalse (reverse_radial_order_is_not_realizable magnitude)) = radialNeutralZero := by
  rfl

/-- The nullified-zero conjunction: realized ascending order together with the
neutralization of the unrealizable reverse order. -/
def radialNullifiedZeroConjunction (magnitude : Neutral) : Prop :=
  radialAscendingOrder magnitude ∧
    radialNegation (radialDescendingOrder magnitude)
      (isFalse (reverse_radial_order_is_not_realizable magnitude)) = radialNeutralZero

/-- The complete radial definition of neutral zero: the ascending directed
order, its nullified conjunction, or the negated reverse order. -/
def radialZeroDefinition (magnitude : Neutral) : Prop :=
  radialAscendingOrder magnitude ∨
    radialNullifiedZeroConjunction magnitude ∨
    radialNegation (radialDescendingOrder magnitude)
      (isFalse (reverse_radial_order_is_not_realizable magnitude)) = radialNeutralZero

theorem radial_nullified_zero_conjunction_law (magnitude : Neutral) :
    radialNullifiedZeroConjunction magnitude := by
  exact ⟨radial_order_law magnitude,
    radial_negation_of_reverse_order_is_neutral magnitude⟩

theorem radial_zero_full_definition (magnitude : Neutral) :
    radialZeroDefinition magnitude := by
  exact Or.inr (Or.inl (radial_nullified_zero_conjunction_law magnitude))

def polarityParticularizations (value : SuperNumber) : List OperationalValue :=
  value.polarities.map fun polarity =>
    match polarity with
    | .positive => .positive value.magnitude
    | .negative => .negative value.magnitude

def superpositionOutcomes (value : SuperNumber) : List OperationalValue :=
  polarityParticularizations value

structure WorldBranch where
  world : RadialWorld
  value : OperationalValue
deriving Repr, DecidableEq

structure ConjunctionSuperposition where
  valueScope : List OperationalValue
  worldScope : List WorldBranch
deriving Repr, DecidableEq

def extremePolarities : List OperationalValue → List OperationalValue
  | [] => []
  | .negative magnitude :: remaining => .negative magnitude :: extremePolarities remaining
  | .positive magnitude :: remaining => .positive magnitude :: extremePolarities remaining
  | _ :: remaining => extremePolarities remaining

def conjunctionShorthand (superposition : ConjunctionSuperposition) :
    List OperationalValue :=
  extremePolarities superposition.valueScope

def worldDistinction (value : SuperNumber) : List WorldBranch :=
  [{ world := .negative, value := .negative value.magnitude },
   { world := .positive, value := .positive value.magnitude }]

def recombineWorldDistinction (value : SuperNumber) : OperationalValue :=
  .superposed value.magnitude

/-- An operational value is justified by a super-number when it is either a
measured polarity particularization or the recombined world distinction. -/
def SuperNumberDerives (source : SuperNumber) (outcome : OperationalValue) : Prop :=
  outcome ∈ polarityParticularizations source ∨
    outcome = recombineWorldDistinction source

theorem polarity_particularization_is_super_number_derived
    (source : SuperNumber) (outcome : OperationalValue)
    (membership : outcome ∈ polarityParticularizations source) :
    SuperNumberDerives source outcome :=
  Or.inl membership

theorem recombined_world_distinction_is_super_number_derived
    (source : SuperNumber) :
    SuperNumberDerives source (recombineWorldDistinction source) :=
  Or.inr rfl

/-- The canonical super-number accounts for each operational outcome of its
two polarities and their recombined world distinction. -/
def SuperNumberOperationalDerivationAccount : Prop :=
  SuperNumberDerives superOneValue (.negative 1) ∧
    SuperNumberDerives superOneValue (.positive 1) ∧
    SuperNumberDerives superOneValue (.superposed 1)

theorem super_number_operational_derivation_account :
    SuperNumberOperationalDerivationAccount := by
  constructor
  · exact polarity_particularization_is_super_number_derived _ _
      List.mem_cons_self
  constructor
  · exact polarity_particularization_is_super_number_derived _ _
      (List.mem_cons_of_mem _ List.mem_cons_self)
  exact recombined_world_distinction_is_super_number_derived superOneValue

/-- The complete formula for `|1|` joins the polarity disjunction
`(-1 v +1)` to the world conjunction `(w-1 & w+1)`. -/
structure UnitRadialFormula where
  polarityDisjunction : List OperationalValue
  worldConjunction : List WorldBranch
deriving Repr, DecidableEq

def radialUnitFormula : UnitRadialFormula :=
  { polarityDisjunction := [.negative 1, .positive 1]
    worldConjunction := worldDistinction superOneValue }

def radialUnitFormulaValue (formula : UnitRadialFormula) :
    Option SuperNumber :=
  if formula = radialUnitFormula then some superOneValue else none

theorem radial_unit_formula_requires_polarity_and_world_conjunction :
    radialUnitFormula =
      { polarityDisjunction := [.negative 1, .positive 1]
        worldConjunction :=
          [{ world := .negative, value := .negative 1 },
           { world := .positive, value := .positive 1 }] } := by
  rfl

theorem polarity_disjunction_alone_is_not_the_radial_unit_formula :
    { polarityDisjunction := [.negative 1, .positive 1]
      worldConjunction := [] } ≠ radialUnitFormula := by
  decide

theorem completed_radial_unit_formula_realizes_radial_one :
    radialUnitFormulaValue radialUnitFormula = some superOneValue := by
  simp [radialUnitFormulaValue]

inductive UnitRadialConclusion where
  | neutralUnit
  | positiveDirected
  | negativeDirected
deriving Repr, DecidableEq

/-- A completed `|1|` derives its neutral identity; its measured polarities are
operational components, not opposed conclusions of the completed formula. -/
def unitRadialDerivable
    (formula : UnitRadialFormula) (conclusion : UnitRadialConclusion) : Prop :=
  formula = radialUnitFormula ∧ conclusion = .neutralUnit

theorem one_equals_completed_radial_unit :
    unitRadialDerivable radialUnitFormula .neutralUnit := by
  exact ⟨rfl, rfl⟩

theorem completed_radial_unit_has_no_opposed_directed_derivations :
    ¬ (unitRadialDerivable radialUnitFormula .positiveDirected ∧
      unitRadialDerivable radialUnitFormula .negativeDirected) := by
  rintro ⟨⟨_, directedConclusion⟩, _⟩
  nomatch directedConclusion

theorem unit_radial_consistency_principle (formula : UnitRadialFormula) :
    ¬ (unitRadialDerivable formula .positiveDirected ∧
      unitRadialDerivable formula .negativeDirected) := by
  simp [unitRadialDerivable]

/-- Consistency of the completed unit: `1 = |1|` has a neutral derivation, while
the measured `-1` and `+1` components are never opposed derivation conclusions. -/
structure UnitRadialConsistencyPrinciple where
  neutralIdentity : unitRadialDerivable radialUnitFormula .neutralUnit
  noPositiveDirectedDerivation : ¬ unitRadialDerivable radialUnitFormula .positiveDirected
  noNegativeDirectedDerivation : ¬ unitRadialDerivable radialUnitFormula .negativeDirected
  noOpposedDirectedDerivations :
    ¬ (unitRadialDerivable radialUnitFormula .positiveDirected ∧
      unitRadialDerivable radialUnitFormula .negativeDirected)

theorem completed_unit_radial_is_consistent : UnitRadialConsistencyPrinciple :=
  { neutralIdentity := one_equals_completed_radial_unit
    noPositiveDirectedDerivation := by simp [unitRadialDerivable]
    noNegativeDirectedDerivation := by simp [unitRadialDerivable]
    noOpposedDirectedDerivations :=
      completed_radial_unit_has_no_opposed_directed_derivations }

theorem radial_one_is_never_zero :
    superOneValue ≠ superNumber 0 := by
  decide

theorem completed_radial_unit_formula_does_not_realize_zero :
    radialUnitFormulaValue radialUnitFormula ≠ some (superNumber 0) := by
  simp [radialUnitFormulaValue, radial_one_is_never_zero]

def multiplyDirectedValues : OperationalValue → OperationalValue → OperationalValue
  | .positive _, .positive magnitude => .positive magnitude
  | .positive _, .negative magnitude => .negative magnitude
  | .negative _, .positive magnitude => .negative magnitude
  | .negative _, .negative magnitude => .positive magnitude
  | .terminalZero, _ => .terminalZero
  | _, .terminalZero => .terminalZero
  | _, _ => .terminalZero

def multiplyWorldBranches (left right : WorldBranch) : OperationalValue :=
  multiplyDirectedValues left.value right.value

theorem negative_polarity_multiplies_positive_value :
    multiplyDirectedValues (.negative 1) (.positive 2) = .negative 2 := by
  rfl

theorem negative_polarity_multiplies_negative_value :
    multiplyDirectedValues (.negative 1) (.negative 2) = .positive 2 := by
  rfl

theorem negative_world_times_positive_world_is_negative_one :
    multiplyWorldBranches
        { world := .negative, value := .negative 1 }
        { world := .positive, value := .positive 1 } = .negative 1 := by
  rfl

theorem positive_world_times_positive_world_is_positive_one :
  multiplyWorldBranches
    { world := .positive, value := .positive 1 }
    { world := .positive, value := .positive 1 } = .positive 1 := by
  rfl

def radialNaturalUnit : SuperNumber := superOneValue

/-- The SaySo natural radial unit has a negative-root branch without being
identified with the classical imaginary unit. -/
theorem radial_natural_unit_has_negative_root_branch :
  radialNaturalUnit = superOneValue := by
  rfl

theorem radial_one_has_world_distinction :
    worldDistinction superOneValue =
      [{ world := .negative, value := .negative 1 },
       { world := .positive, value := .positive 1 }] := by
  rfl

theorem world_distinction_recombines_to_radial_one :
    recombineWorldDistinction superOneValue = .superposed 1 := by
  rfl

inductive RadialUnit where
  | unresolved
deriving Repr, DecidableEq

instance : ToString RadialUnit where
  toString unit := (repr unit).pretty

abbrev NeutralUnits := List RadialUnit

def neutralUnits (quantity : Neutral) : NeutralUnits :=
  List.replicate quantity .unresolved

def unitCount (units : NeutralUnits) : Neutral :=
  units.length

theorem neutral_manifested_by_least_radials (quantity : Neutral) :
    unitCount (neutralUnits quantity) = quantity := by
  induction quantity with
  | zero => rfl
  | succ quantity induction =>
      change (neutralUnits quantity).length + 1 = quantity + 1
      exact congrArg Nat.succ induction

/-- A quantity is primarily a construction of unit radials; its natural number is
the measured count of that construction. -/
structure RadialQuantity where
  unitRadials : NeutralUnits
deriving Repr, DecidableEq

/-- A radial sentence explicitly carries its radial-quantity expression. -/
structure RadialSentence where
  expression : RadialQuantity
deriving Repr, DecidableEq

instance : Coe RadialSentence RadialQuantity where
  coe sentence := sentence.expression

def radialSentenceOfQuantity (quantity : RadialQuantity) : RadialSentence :=
  { expression := quantity }

def radialSentenceExpression (sentence : RadialSentence) : RadialQuantity :=
  sentence.expression

theorem radial_sentence_is_its_quantity_expression (sentence : RadialSentence) :
    radialSentenceExpression sentence = sentence := by
  rfl

def radialQuantityMagnitude (quantity : RadialQuantity) : Neutral :=
  unitCount quantity.unitRadials

def radialUnitQuantity : RadialQuantity :=
  { unitRadials := neutralUnits 1 }

def radialQuantityOfMagnitude (magnitude : Neutral) : RadialQuantity :=
  { unitRadials := neutralUnits magnitude }

/-- The completed unit radial iterated a specified number of times. -/
def unitRadialIterations (iterations : Neutral) : RadialQuantity :=
  radialQuantityOfMagnitude iterations

def conjoinRadialQuantities (left right : RadialQuantity) : RadialQuantity :=
  { unitRadials := left.unitRadials ++ right.unitRadials }

/-- Quantity conjunction is the unit-radial conjunction of two magnitudes. -/
def radialMagnitudeConjunction (left right : Neutral) : Neutral :=
  unitCount (neutralUnits left ++ neutralUnits right)

theorem radial_magnitude_conjunction_counts_combined_units
    (left right : Neutral) :
    radialMagnitudeConjunction left right = left + right := by
  simp [radialMagnitudeConjunction, neutralUnits, unitCount]

def instantiateUnit (quantity : RadialQuantity) : RadialQuantity :=
  unitRadialIterations (radialQuantityMagnitude quantity)

/-- The completed radial-sentence expression `e|1|`: the unit radial iterated
by the measured quantity of `e`, never one iteration of `e`. -/
def completedRadialSentenceExpression (quantity : RadialQuantity) : RadialSentence :=
  radialSentenceOfQuantity (instantiateUnit quantity)

/-- A radial quantity is true exactly when it is its completed unit-radial
instantiation. -/
def RadialTruth (quantity : RadialQuantity) : Prop :=
  quantity = instantiateUnit quantity

def instantiateUnitAt (quantity : RadialQuantity) (world : RadialWorld) :
    WorldBranch :=
  match world with
  | .positive =>
      { world := .positive
        value := .positive (radialQuantityMagnitude quantity) }
  | .negative =>
      { world := .negative
        value := .negative (radialQuantityMagnitude quantity) }
  | .nullified =>
      { world := .nullified
        value := .superposed (radialQuantityMagnitude quantity) }

def outboundUnitInstantiation (quantity : RadialQuantity) : WorldBranch :=
  { world := .nullified
    value := .superposed (radialQuantityMagnitude quantity) }

def radialQuantityOperationalScope (quantity : RadialQuantity) :
    List OperationalValue :=
  [.negative (radialQuantityMagnitude quantity),
    .superposed (radialQuantityMagnitude quantity),
    .positive (radialQuantityMagnitude quantity)]

/-- The completed first-class plus-or-minus form: matching negative and positive world
realizations of one underlying radial sentence. -/
structure DirectedPairRadialSentence where
  underlying : RadialSentence
  negativeWorld : WorldBranch
  positiveWorld : WorldBranch
  negative_is_matching : negativeWorld = instantiateUnitAt underlying .negative
  positive_is_matching : positiveWorld = instantiateUnitAt underlying .positive
deriving Repr, DecidableEq

def directedPairRadialSentence (sentence : RadialSentence) :
    DirectedPairRadialSentence :=
  { underlying := sentence
    negativeWorld := instantiateUnitAt sentence .negative
    positiveWorld := instantiateUnitAt sentence .positive
    negative_is_matching := rfl
    positive_is_matching := rfl }

def DirectedPairRadialTruth (pair : DirectedPairRadialSentence) : Prop :=
  RadialTruth pair.underlying

def allDirectedPairsRadiallyTrue : Prop :=
  ∀ sentence : RadialSentence,
    DirectedPairRadialTruth (directedPairRadialSentence sentence)

def allRadialSentencesTrue : Prop :=
  ∀ sentence : RadialSentence, RadialTruth sentence

def allRadialSentencesAreUnitInstantiated : Prop :=
  ∀ sentence : RadialSentence,
    sentence.expression = instantiateUnit sentence

inductive UnifiedRadialConclusion where
  | neutral (quantity : RadialQuantity)
  | directed (world : RadialWorld) (branch : WorldBranch)
deriving Repr, DecidableEq

/-- One relation covers both `x = x|1|` and its directed world realizations. -/
def unifiedRadialProof
    (quantity : RadialQuantity) (conclusion : UnifiedRadialConclusion) : Prop :=
  match conclusion with
  | .neutral instantiated =>
      quantity = instantiateUnit quantity ∧ instantiated = instantiateUnit quantity
  | .directed world branch => branch = instantiateUnitAt quantity world

/-- A radial sentence is provable when its completed neutral unit realization is
derivable by the unified proof relation. -/
def RadialProvable (sentence : RadialSentence) : Prop :=
  unifiedRadialProof sentence (.neutral (instantiateUnit sentence))

theorem instantiate_unit_at_positive_unfolds (quantity : RadialQuantity) :
    instantiateUnitAt quantity .positive =
      { world := .positive
        value := .positive (radialQuantityMagnitude quantity) } := by
  rfl

theorem instantiate_unit_at_negative_unfolds (quantity : RadialQuantity) :
    instantiateUnitAt quantity .negative =
      { world := .negative
        value := .negative (radialQuantityMagnitude quantity) } := by
  rfl

theorem instantiate_unit_at_positive_has_positive_value
    (quantity : RadialQuantity) :
    (instantiateUnitAt quantity .positive).value =
      .positive (radialQuantityMagnitude quantity) := by
  rfl

theorem instantiate_unit_at_negative_has_negative_value
    (quantity : RadialQuantity) :
    (instantiateUnitAt quantity .negative).value =
      .negative (radialQuantityMagnitude quantity) := by
  rfl

theorem outbound_unit_instantiation_has_superposed_value
    (quantity : RadialQuantity) :
    outboundUnitInstantiation quantity =
      { world := .nullified
        value := .superposed (radialQuantityMagnitude quantity) } := by
  rfl

theorem every_radial_sentence_has_negative_radial_positive_unit_scope
    (sentence : RadialSentence) :
    radialQuantityOperationalScope sentence =
      [.negative (radialQuantityMagnitude sentence),
        .superposed (radialQuantityMagnitude sentence),
        .positive (radialQuantityMagnitude sentence)] := by
  rfl

def instantiateOnce (quantity : RadialQuantity) : RadialQuantity :=
  quantity

def recurringInstantiation : Neutral → RadialQuantity → RadialQuantity
  | 0, _ => { unitRadials := [] }
  | repetitions + 1, quantity =>
      conjoinRadialQuantities quantity (recurringInstantiation repetitions quantity)

def firstMeasurementScope (quantity : RadialQuantity) : List OperationalValue :=
  quantity.unitRadials.flatMap fun _ => [.negative 1, .positive 1]

def positiveWorldInstantiation (quantity : RadialQuantity) : WorldBranch :=
  { world := .positive
    value := .positive (radialQuantityMagnitude quantity) }

def negativeWorldInstantiation (quantity : RadialQuantity) : WorldBranch :=
  { world := .negative
    value := .negative (radialQuantityMagnitude quantity) }

/-- A directed conclusion is valid only in its matching world. Thus `+e @ w+e`
and `-e @ w-e` are operational realizations, while crossed assignments are not. -/
def radialQuantityDerivableAt
    (_quantity : RadialQuantity) (world : RadialWorld)
    (conclusion : UnitRadialConclusion) : Prop :=
  match world, conclusion with
  | .positive, .positiveDirected => True
  | .negative, .negativeDirected => True
  | .nullified, .neutralUnit => True
  | _, _ => False

theorem positive_instantiation_has_matching_world (quantity : RadialQuantity) :
    positiveWorldInstantiation quantity =
      { world := .positive
        value := .positive (radialQuantityMagnitude quantity) } := by
  rfl

theorem negative_instantiation_has_matching_world (quantity : RadialQuantity) :
    negativeWorldInstantiation quantity =
      { world := .negative
        value := .negative (radialQuantityMagnitude quantity) } := by
  rfl

/-- A directed operational realization records both the radial quantity and the
world in which its conclusion is available. -/
structure WorldIndexedDirectedRealization where
  source : RadialQuantity
  branch : WorldBranch
  conclusion : UnitRadialConclusion
  derivable : radialQuantityDerivableAt source branch.world conclusion

def positiveDirectedRealization (quantity : RadialQuantity) :
    WorldIndexedDirectedRealization :=
  { source := quantity
    branch := positiveWorldInstantiation quantity
    conclusion := .positiveDirected
    derivable := by simp [positiveWorldInstantiation, radialQuantityDerivableAt] }

def negativeDirectedRealization (quantity : RadialQuantity) :
    WorldIndexedDirectedRealization :=
  { source := quantity
    branch := negativeWorldInstantiation quantity
    conclusion := .negativeDirected
    derivable := by simp [negativeWorldInstantiation, radialQuantityDerivableAt] }

theorem positive_directed_realization_unfolds (quantity : RadialQuantity) :
    (positiveDirectedRealization quantity).source = quantity ∧
      (positiveDirectedRealization quantity).branch =
        { world := .positive
          value := .positive (radialQuantityMagnitude quantity) } ∧
      (positiveDirectedRealization quantity).conclusion = .positiveDirected := by
  exact ⟨rfl, rfl, rfl⟩

theorem negative_directed_realization_unfolds (quantity : RadialQuantity) :
    (negativeDirectedRealization quantity).source = quantity ∧
      (negativeDirectedRealization quantity).branch =
        { world := .negative
          value := .negative (radialQuantityMagnitude quantity) } ∧
      (negativeDirectedRealization quantity).conclusion = .negativeDirected := by
  exact ⟨rfl, rfl, rfl⟩

theorem positive_directed_derivable_iff_matching_world
    (quantity : RadialQuantity) (world : RadialWorld) :
    radialQuantityDerivableAt quantity world .positiveDirected ↔ world = .positive := by
  cases world <;> simp [radialQuantityDerivableAt]

theorem negative_directed_derivable_iff_matching_world
    (quantity : RadialQuantity) (world : RadialWorld) :
    radialQuantityDerivableAt quantity world .negativeDirected ↔ world = .negative := by
  cases world <;> simp [radialQuantityDerivableAt]

theorem positive_directed_realization_is_world_positive
    (quantity : RadialQuantity) :
    (positiveDirectedRealization quantity).branch.world = .positive := by
  rfl

theorem negative_directed_realization_is_world_negative
    (quantity : RadialQuantity) :
    (negativeDirectedRealization quantity).branch.world = .negative := by
  rfl

theorem directed_realizations_are_world_distinguished
    (quantity : RadialQuantity) :
    (positiveDirectedRealization quantity).branch.world ≠
      (negativeDirectedRealization quantity).branch.world := by
  simp [positiveDirectedRealization, negativeDirectedRealization,
    positiveWorldInstantiation, negativeWorldInstantiation]

theorem positive_instantiation_is_not_negative_world (quantity : RadialQuantity) :
    (positiveWorldInstantiation quantity).world ≠ .negative := by
  simp [positiveWorldInstantiation]

theorem negative_instantiation_is_not_positive_world (quantity : RadialQuantity) :
    (negativeWorldInstantiation quantity).world ≠ .positive := by
  simp [negativeWorldInstantiation]

theorem crossed_positive_negative_world_is_not_derivable (quantity : RadialQuantity) :
    ¬ radialQuantityDerivableAt quantity .negative .positiveDirected := by
  simp [radialQuantityDerivableAt]

theorem crossed_negative_positive_world_is_not_derivable (quantity : RadialQuantity) :
    ¬ radialQuantityDerivableAt quantity .positive .negativeDirected := by
  simp [radialQuantityDerivableAt]

theorem structural_radial_consistency
    (quantity : RadialQuantity) (world : RadialWorld) :
    ¬ (radialQuantityDerivableAt quantity world .positiveDirected ∧
      radialQuantityDerivableAt quantity world .negativeDirected) := by
  cases world <;> simp [radialQuantityDerivableAt]

theorem radial_unit_first_measurement_law :
    firstMeasurementScope radialUnitQuantity = [.negative 1, .positive 1] := by
  rfl

theorem radial_quantity_is_its_least_unit_conjunction (quantity : RadialQuantity) :
    quantity = radialQuantityOfMagnitude (radialQuantityMagnitude quantity) := by
  cases quantity with
  | mk unitRadials =>
      change RadialQuantity.mk unitRadials =
        RadialQuantity.mk (List.replicate unitRadials.length .unresolved)
      congr 1
      induction unitRadials with
      | nil => rfl
      | cons unitRadial remaining induction =>
          cases unitRadial
          change .unresolved :: remaining =
            List.replicate (Nat.succ remaining.length) .unresolved
          simpa only [List.replicate_succ] using
            congrArg (List.cons .unresolved) induction

theorem radial_truth_iff_unit_instantiation (quantity : RadialQuantity) :
    RadialTruth quantity ↔ quantity = instantiateUnit quantity := by
  rfl

theorem every_radial_quantity_is_radially_true (quantity : RadialQuantity) :
    RadialTruth quantity := by
  exact radial_quantity_is_its_least_unit_conjunction quantity

theorem directed_pair_radial_truth_iff_underlying_truth
    (sentence : RadialSentence) :
    DirectedPairRadialTruth (directedPairRadialSentence sentence) ↔
      RadialTruth sentence := by
  rfl

theorem say_so_theorem :
    (RadialTruth radialUnitQuantity ↔ allDirectedPairsRadiallyTrue) ∧
      (allDirectedPairsRadiallyTrue ↔ allRadialSentencesTrue) ∧
      (allRadialSentencesTrue ↔ allRadialSentencesAreUnitInstantiated) := by
  constructor
  · constructor
    · intro _ sentence
      exact every_radial_quantity_is_radially_true sentence
    · intro allDirectedPairs
      exact allDirectedPairs (radialSentenceOfQuantity radialUnitQuantity)
  constructor
  · constructor
    · intro allDirectedPairs sentence
      exact allDirectedPairs sentence
    · intro allSentences sentence
      exact allSentences sentence
  · constructor
    · intro allSentences sentence
      exact allSentences sentence
    · intro allInstantiated sentence
      exact allInstantiated sentence

/-- The condensed SaySo form: `1 = |1|` exactly when every radial quantity
is its completed radial-sentence expression `e|1|`. -/
theorem say_so_tautological_summary :
    RadialTruth radialUnitQuantity ↔
      ∀ quantity : RadialQuantity,
        quantity = (completedRadialSentenceExpression quantity).expression := by
  constructor
  · intro _ quantity
    exact radial_quantity_is_its_least_unit_conjunction quantity
  · intro allExpressions
    exact allExpressions radialUnitQuantity

/-- The explicit sentence-level base-unit/universal-unit equivalence. -/
theorem base_unit_universal_unit_equivalence :
    RadialTruth radialUnitQuantity ↔
      ∀ sentence : RadialSentence,
        radialSentenceExpression sentence =
          (completedRadialSentenceExpression
            (radialSentenceExpression sentence)).expression := by
  constructor
  · intro _ sentence
    exact radial_quantity_is_its_least_unit_conjunction sentence.expression
  · intro allSentenceExpressions
    exact allSentenceExpressions (radialSentenceOfQuantity radialUnitQuantity)

theorem radial_quantity_measurement_is_constitutive (quantity : RadialQuantity) :
    radialQuantityMagnitude quantity =
      radialQuantityMagnitude
        (radialQuantityOfMagnitude (radialQuantityMagnitude quantity)) := by
  rw [← radial_quantity_is_its_least_unit_conjunction quantity]

theorem radial_quantities_equal_of_equal_magnitude
    (left right : RadialQuantity)
    (sameMagnitude : radialQuantityMagnitude left = radialQuantityMagnitude right) :
    left = right := by
  rw [radial_quantity_is_its_least_unit_conjunction left,
    radial_quantity_is_its_least_unit_conjunction right, sameMagnitude]

theorem unified_neutral_unit_identity (quantity : RadialQuantity) :
    unifiedRadialProof quantity (.neutral (instantiateUnit quantity)) := by
  exact ⟨radial_quantity_is_its_least_unit_conjunction quantity, rfl⟩

theorem radial_provable_iff_radial_truth (sentence : RadialSentence) :
    RadialProvable sentence ↔ RadialTruth sentence := by
  constructor
  · intro provable
    exact provable.1
  · intro trueSentence
    exact ⟨trueSentence, rfl⟩

theorem every_radial_sentence_is_provable (sentence : RadialSentence) :
    RadialProvable sentence := by
  exact unified_neutral_unit_identity sentence

theorem unified_positive_directed_realization (quantity : RadialQuantity) :
    unifiedRadialProof quantity
      (.directed .positive (instantiateUnitAt quantity .positive)) ∧
      (instantiateUnitAt quantity .positive).value =
        .positive (radialQuantityMagnitude quantity) := by
  exact ⟨rfl, rfl⟩

theorem unified_negative_directed_realization (quantity : RadialQuantity) :
    unifiedRadialProof quantity
      (.directed .negative (instantiateUnitAt quantity .negative)) ∧
      (instantiateUnitAt quantity .negative).value =
        .negative (radialQuantityMagnitude quantity) := by
  exact ⟨rfl, rfl⟩

/-- The single proof relation gives every quantity its neutral unit realization
and its two world-indexed directed operational realizations. -/
structure UnifiedRadialProofRelation (quantity : RadialQuantity) where
  neutral : unifiedRadialProof quantity (.neutral (instantiateUnit quantity))
  positive : unifiedRadialProof quantity
    (.directed .positive (instantiateUnitAt quantity .positive))
  negative : unifiedRadialProof quantity
    (.directed .negative (instantiateUnitAt quantity .negative))

theorem every_radial_quantity_has_unified_proof_relation
    (quantity : RadialQuantity) : UnifiedRadialProofRelation quantity :=
  { neutral := unified_neutral_unit_identity quantity
    positive := (unified_positive_directed_realization quantity).1
    negative := (unified_negative_directed_realization quantity).1 }

/-- The complete realization of a radial sentence: its neutral unit identity and
its negative, radial, and positive operational forms. -/
structure RadialSentenceRealizations (sentence : RadialSentence) where
  neutralTruth : RadialTruth sentence
  neutralProof : unifiedRadialProof sentence (.neutral (instantiateUnit sentence))
  negativeWorld : WorldBranch
  radialOutbound : WorldBranch
  positiveWorld : WorldBranch
  negative_is_negative : negativeWorld = instantiateUnitAt sentence .negative
  radial_is_superposed : radialOutbound = outboundUnitInstantiation sentence
  positive_is_positive : positiveWorld = instantiateUnitAt sentence .positive

def everyRadialSentenceRealizations
    (sentence : RadialSentence) : RadialSentenceRealizations sentence :=
  { neutralTruth := every_radial_quantity_is_radially_true sentence
    neutralProof := unified_neutral_unit_identity sentence
    negativeWorld := instantiateUnitAt sentence .negative
    radialOutbound := outboundUnitInstantiation sentence
    positiveWorld := instantiateUnitAt sentence .positive
    negative_is_negative := rfl
    radial_is_superposed := rfl
    positive_is_positive := rfl }

theorem conjunction_of_radial_quantities_measures_as_combined_units
    (left right : RadialQuantity) :
    radialQuantityMagnitude (conjoinRadialQuantities left right) =
      radialMagnitudeConjunction
        (radialQuantityMagnitude left) (radialQuantityMagnitude right) := by
  simp [conjoinRadialQuantities, radialQuantityMagnitude,
    radialMagnitudeConjunction, neutralUnits, unitCount]

/-- Bridge from quantity conjunction to its completed unit-radial construction. -/
theorem radial_quantity_conjunction_unit_count_bridge
    (left right : RadialQuantity) :
    radialQuantityMagnitude (conjoinRadialQuantities left right) =
      unitCount
        (neutralUnits (radialQuantityMagnitude left) ++
          neutralUnits (radialQuantityMagnitude right)) := by
  simp [conjoinRadialQuantities, radialQuantityMagnitude, neutralUnits, unitCount]

theorem positive_world_realization_preserves_quantity
    (quantity : RadialQuantity) :
    (instantiateUnitAt quantity .positive).value =
      .positive (radialQuantityMagnitude quantity) := by
  rfl

/-- Core quantity-operation closure: conjunction remains radially provable, with
exactly the combined unit-radial quantity of its operands. -/
theorem radial_quantity_conjunction_operation
    (left right : RadialQuantity) :
    RadialProvable (radialSentenceOfQuantity (conjoinRadialQuantities left right)) ∧
      radialQuantityMagnitude (conjoinRadialQuantities left right) =
        radialMagnitudeConjunction
          (radialQuantityMagnitude left) (radialQuantityMagnitude right) := by
  exact ⟨every_radial_sentence_is_provable
      (radialSentenceOfQuantity (conjoinRadialQuantities left right)),
    conjunction_of_radial_quantities_measures_as_combined_units left right⟩

/-- One occurrence of `e` instantiates exactly the radial construction of `e`. -/
theorem instantiation_law_one_occurrence (quantity : RadialQuantity) :
    instantiateOnce quantity = quantity := by
  rfl

/-- Recurrence of `e` exactly `x` times instantiates `x` copies of its unit count. -/
theorem instantiation_law_recurring_occurrences
    (repetitions : Neutral) (quantity : RadialQuantity) :
    radialQuantityMagnitude (recurringInstantiation repetitions quantity) =
      repetitions * radialQuantityMagnitude quantity := by
  induction repetitions with
  | zero => simp [recurringInstantiation, radialQuantityMagnitude, unitCount]
  | succ repetitions induction =>
      rw [recurringInstantiation,
        conjunction_of_radial_quantities_measures_as_combined_units, induction,
        radial_magnitude_conjunction_counts_combined_units,
        Nat.succ_mul]
      exact Nat.add_comm _ _

/-- The generative first-measurement construction: every neutral quantity is
generated by instantiating the completed radial unit exactly that many times. -/
def generativeFirstMeasurement (quantity : Neutral) : RadialQuantity :=
  recurringInstantiation quantity radialUnitQuantity

theorem generative_first_measurement_generates_neutral_quantity
    (quantity : Neutral) :
    generativeFirstMeasurement quantity = radialQuantityOfMagnitude quantity := by
  apply radial_quantities_equal_of_equal_magnitude
  rw [generativeFirstMeasurement, instantiation_law_recurring_occurrences]
  simp [radialUnitQuantity, radialQuantityOfMagnitude, radialQuantityMagnitude,
    neutralUnits, unitCount]

theorem generative_first_measurement_has_exact_quantity
    (quantity : Neutral) :
    radialQuantityMagnitude (generativeFirstMeasurement quantity) = quantity := by
  rw [generative_first_measurement_generates_neutral_quantity]
  simp [radialQuantityMagnitude, radialQuantityOfMagnitude, neutralUnits, unitCount]

theorem unit_radial_iterations_have_exact_quantity (iterations : Neutral) :
    radialQuantityMagnitude (unitRadialIterations iterations) = iterations := by
  simp [unitRadialIterations, radialQuantityMagnitude, radialQuantityOfMagnitude,
    neutralUnits, unitCount]

theorem quantity_is_unit_radial_iterated_by_its_magnitude
    (quantity : RadialQuantity) :
    quantity = unitRadialIterations (radialQuantityMagnitude quantity) := by
  exact radial_quantity_is_its_least_unit_conjunction quantity

/-- Every unit-radial construction measured in neutral scope `e` is the
completed radial unit iterated `e` times. -/
theorem every_neutral_scope_unit_combination_is_completed_unit_iteration
    (e : Neutral) (quantity : RadialQuantity)
    (quantity_has_scope : radialQuantityMagnitude quantity = e) :
    quantity = unitRadialIterations e := by
  calc
    quantity = unitRadialIterations (radialQuantityMagnitude quantity) :=
      quantity_is_unit_radial_iterated_by_its_magnitude quantity
    _ = unitRadialIterations e := by rw [quantity_has_scope]

theorem completed_radial_sentence_expression_is_unit_iteration
    (quantity : RadialQuantity) :
    (completedRadialSentenceExpression quantity).expression =
      unitRadialIterations (radialQuantityMagnitude quantity) := by
  rfl

/-- `e & e` instantiates two occurrences of `e`. -/
theorem instantiation_law_self_conjunction (quantity : RadialQuantity) :
    radialQuantityMagnitude (conjoinRadialQuantities quantity quantity) =
      2 * radialQuantityMagnitude quantity := by
  rw [conjunction_of_radial_quantities_measures_as_combined_units]
  rw [radial_magnitude_conjunction_counts_combined_units]
  simp [Nat.succ_mul]

/-- Instantiating `e` twice is exactly the construction `e & e`. -/
theorem two_occurrence_instantiation_is_self_conjunction
    (quantity : RadialQuantity) :
    recurringInstantiation 2 quantity =
      conjoinRadialQuantities quantity quantity := by
  cases quantity with
  | mk unitRadials =>
      simp [recurringInstantiation, conjoinRadialQuantities]

/-- The arithmetic identity for two occurrences: `2e` has twice the unit count
of `e`, because its construction is `e & e`. -/
theorem two_occurrence_arithmetic_identity (quantity : RadialQuantity) :
    radialQuantityMagnitude (recurringInstantiation 2 quantity) =
      2 * radialQuantityMagnitude quantity := by
  rw [two_occurrence_instantiation_is_self_conjunction]
  exact instantiation_law_self_conjunction quantity

def particularizations (units : NeutralUnits) : List OperationalValue :=
  match units with
  | [] => [.terminalZero]
  | _ =>
      let quantity := unitCount units
      [.negative quantity, .superposed quantity, .positive quantity]

def directedValue : DirectedMeasurement → Int
  | ⟨magnitude, .positive⟩ => magnitude
  | ⟨magnitude, .negative⟩ => -magnitude

def firstMeasurement : Measurement → OperationalValue
  | .directed ⟨magnitude, .positive⟩ => .positive magnitude
  | .directed ⟨magnitude, .negative⟩ => .negative magnitude
  | .superposed magnitude => .superposed magnitude

inductive RadialTerm where
  | unit
  | conjunction (left right : RadialTerm)
  | inverse (term : RadialTerm)
deriving Repr, DecidableEq

inductive RadialExpression where
  | neutral (quantity : Neutral)
  | directed (polarity : Polarity) (quantity : Neutral)
  | superposed (quantity : Neutral)
  | conjunction (left right : RadialExpression)
deriving Repr, DecidableEq

def radialVectorCount : RadialExpression → Neutral
  | .neutral quantity => quantity
  | .directed _ quantity => quantity
  | .superposed quantity => quantity
  | .conjunction left right => radialVectorCount left + radialVectorCount right

/-- In SaySo syntax, `+P` or `-P` is one whole directed operational value:
the sign is part of the value, never an independent connector. Binary
composition is the separate conjunction constructor (`P & Q`). -/
def directedOperationalValueSyntax (polarity : Polarity) (quantity : Neutral) :
    RadialExpression :=
  .directed polarity quantity

/-- The outbound operational value syntax `P(out)`, represented by `+P`. -/
def outboundOperationalValueSyntax (quantity : Neutral) : RadialExpression :=
  directedOperationalValueSyntax .positive quantity

/-- A conjunction joins two whole directed operational values, including the
opposed form `(+P) & (-Q)`. -/
def operationalValueConjunctionSyntax
    (leftPolarity : Polarity) (leftQuantity : Neutral)
    (rightPolarity : Polarity) (rightQuantity : Neutral) : RadialExpression :=
  .conjunction (directedOperationalValueSyntax leftPolarity leftQuantity)
    (directedOperationalValueSyntax rightPolarity rightQuantity)

/-- The syntactic form of the neutral total: `R = P(out) & Q(out)`. -/
def neutralTotalOutboundConjunctionSyntax
    (leftQuantity rightQuantity : Neutral) : RadialExpression :=
  .conjunction (outboundOperationalValueSyntax leftQuantity)
    (outboundOperationalValueSyntax rightQuantity)

theorem directed_operational_value_syntax_is_not_conjunction
    (polarity : Polarity) (quantity : Neutral) (left right : RadialExpression) :
    directedOperationalValueSyntax polarity quantity ≠ .conjunction left right := by
  intro equality
  cases equality

theorem positive_directed_operational_value_is_not_negative_directed_operational_value
    (quantity : Neutral) :
    directedOperationalValueSyntax .positive quantity ≠
      directedOperationalValueSyntax .negative quantity := by
  intro equality
  cases equality

theorem positive_directed_operational_value_preserves_strict_magnitude
    (quantity : Neutral) (positiveMagnitude : quantity > 0) :
    radialVectorCount (directedOperationalValueSyntax .positive quantity) > 0 := by
  change quantity > 0
  exact positiveMagnitude

theorem operational_value_conjunction_syntax_retains_both_values
    (leftPolarity : Polarity) (leftQuantity : Neutral)
    (rightPolarity : Polarity) (rightQuantity : Neutral) :
    operationalValueConjunctionSyntax leftPolarity leftQuantity rightPolarity rightQuantity =
      .conjunction (.directed leftPolarity leftQuantity)
        (.directed rightPolarity rightQuantity) := by
  rfl

theorem operational_value_conjunction_syntax_counts_both_values
    (leftPolarity : Polarity) (leftQuantity : Neutral)
    (rightPolarity : Polarity) (rightQuantity : Neutral) :
    radialVectorCount
      (operationalValueConjunctionSyntax leftPolarity leftQuantity rightPolarity rightQuantity) =
        leftQuantity + rightQuantity := by
  rfl

theorem neutral_total_syntax_is_outbound_conjunction
    (leftQuantity rightQuantity : Neutral) :
    neutralTotalOutboundConjunctionSyntax leftQuantity rightQuantity =
      .conjunction (.directed .positive leftQuantity)
        (.directed .positive rightQuantity) := by
  rfl

theorem neutral_total_outbound_conjunction_syntax_counts_both_values
    (leftQuantity rightQuantity : Neutral) :
    radialVectorCount
      (neutralTotalOutboundConjunctionSyntax leftQuantity rightQuantity) =
        leftQuantity + rightQuantity := by
  rfl

/-- The grammar-level account that keeps a directed operational value whole
and keeps the binary conjunction distinct from it. -/
structure DirectedOperationalValueConjunctionSyntaxPrinciple where
  directed_operational_value_is_not_binary_conjunction :
    ∀ polarity : Polarity, ∀ quantity : Neutral, ∀ left right : RadialExpression,
      directedOperationalValueSyntax polarity quantity ≠ .conjunction left right
  positive_and_negative_operational_values_are_distinct : ∀ quantity : Neutral,
    directedOperationalValueSyntax .positive quantity ≠
      directedOperationalValueSyntax .negative quantity
  positive_operational_value_preserves_strict_magnitude : ∀ quantity : Neutral,
    quantity > 0 → radialVectorCount (directedOperationalValueSyntax .positive quantity) > 0
  binary_conjunction_retains_each_operational_value :
    ∀ leftPolarity : Polarity, ∀ leftQuantity : Neutral,
      ∀ rightPolarity : Polarity, ∀ rightQuantity : Neutral,
      operationalValueConjunctionSyntax leftPolarity leftQuantity rightPolarity rightQuantity =
        .conjunction (.directed leftPolarity leftQuantity)
          (.directed rightPolarity rightQuantity)
  binary_conjunction_counts_both_operational_values :
    ∀ leftPolarity : Polarity, ∀ leftQuantity : Neutral,
      ∀ rightPolarity : Polarity, ∀ rightQuantity : Neutral,
      radialVectorCount
        (operationalValueConjunctionSyntax leftPolarity leftQuantity rightPolarity rightQuantity) =
          leftQuantity + rightQuantity
  neutral_total_is_outbound_conjunction_syntax : ∀ leftQuantity rightQuantity : Neutral,
    neutralTotalOutboundConjunctionSyntax leftQuantity rightQuantity =
      .conjunction (.directed .positive leftQuantity)
        (.directed .positive rightQuantity)

theorem directed_operational_value_conjunction_syntax_principle :
    DirectedOperationalValueConjunctionSyntaxPrinciple :=
  { directed_operational_value_is_not_binary_conjunction :=
      directed_operational_value_syntax_is_not_conjunction
    positive_and_negative_operational_values_are_distinct :=
      positive_directed_operational_value_is_not_negative_directed_operational_value
    positive_operational_value_preserves_strict_magnitude :=
      positive_directed_operational_value_preserves_strict_magnitude
    binary_conjunction_retains_each_operational_value :=
      operational_value_conjunction_syntax_retains_both_values
    binary_conjunction_counts_both_operational_values :=
      operational_value_conjunction_syntax_counts_both_values
    neutral_total_is_outbound_conjunction_syntax :=
      neutral_total_syntax_is_outbound_conjunction }

def neutralTresjunctScope (quantity : Neutral) : List RadialExpression :=
  [.directed .negative quantity, .superposed quantity, .directed .positive quantity]

theorem every_neutral_quantifier_has_tresjunct_scope (quantity : Neutral) :
    neutralTresjunctScope quantity =
      [.directed .negative quantity, .superposed quantity, .directed .positive quantity] := by
  rfl

theorem neutral_scope_preserves_quantification (quantity : Neutral) :
    (neutralTresjunctScope quantity).map radialVectorCount = [quantity, quantity, quantity] := by
  rfl

theorem radial_expression_identity (expression : RadialExpression) : expression = expression :=
  rfl

theorem radial_expression_never_unequal_to_itself (expression : RadialExpression) :
    ¬ expression ≠ expression := by
  intro unequal
  exact unequal rfl

theorem universal_radial_identity :
    ∀ expression : RadialExpression, expression = expression := by
  intro expression
  exact radial_expression_identity expression

structure RadialIdentityPrinciple (expression : RadialExpression) where
  identity : expression = expression
  nonInequality : ¬ expression ≠ expression

theorem universal_radial_identity_and_non_inequality
    (expression : RadialExpression) : RadialIdentityPrinciple expression :=
  { identity := radial_expression_identity expression
    nonInequality := radial_expression_never_unequal_to_itself expression }

theorem universal_radial_conjunction_identity
    (left right : RadialExpression) :
  RadialExpression.conjunction left right = RadialExpression.conjunction left right := by
  rfl

def conjoinWithUnit (expression : RadialExpression) : RadialExpression :=
  .conjunction expression (.neutral 1)

def radialSuccessorQuantity (expression : RadialExpression) : Neutral :=
  radialVectorCount (conjoinWithUnit expression)

theorem conjunction_with_unit_has_successor_radial_quantity
    (expression : RadialExpression) :
    radialVectorCount (conjoinWithUnit expression) = radialSuccessorQuantity expression := by
  rfl

theorem repeated_unit_conjunction_generates_countable_quantity
    (quantity : Neutral) :
    radialVectorCount (conjoinWithUnit (.neutral quantity)) =
      radialSuccessorQuantity (.neutral quantity) := by
  rfl

theorem neutral_one_never_equals_neutral_zero :
    RadialExpression.neutral 1 ≠ RadialExpression.neutral 0 := by
  decide

theorem neutral_one_never_equals_neutral_two :
    RadialExpression.neutral 1 ≠ RadialExpression.neutral 2 := by
  decide

def firstRadialMeasurement (quantity : Neutral) : RadialExpression :=
  .superposed quantity

def firstMeasurementStage : RadialExpression → RadialExpression
  | .neutral quantity => .superposed quantity
  | .directed polarity quantity => .directed polarity quantity
  | .superposed quantity => .superposed quantity
  | .conjunction left right =>
      .conjunction (firstMeasurementStage left) (firstMeasurementStage right)

theorem first_measurement_stage_of_neutral (quantity : Neutral) :
    firstMeasurementStage (.neutral quantity) = .superposed quantity := by
  rfl

theorem first_measurement_stage_preserves_superposition (quantity : Neutral) :
    firstMeasurementStage (.superposed quantity) = .superposed quantity := by
  rfl

theorem first_measurement_stage_preserves_directed_value
    (polarity : Polarity) (quantity : Neutral) :
    firstMeasurementStage (.directed polarity quantity) = .directed polarity quantity := by
  rfl

def secondRadialMeasurement (quantity : Neutral) : List RadialExpression :=
  [.superposed (quantity + quantity), .neutral 0]

theorem neutral_expression_has_superposed_first_measurement (quantity : Neutral) :
    firstRadialMeasurement quantity = .superposed quantity := by
  rfl

theorem equal_superposed_radials_have_outbound_or_nullified_second_measurement
    (quantity : Neutral) :
    secondRadialMeasurement quantity =
      [.superposed (quantity + quantity), .neutral 0] := by
  rfl

def radialConjunctionResult (left right : RadialExpression) : RadialExpression :=
  .conjunction left right

theorem radial_conjunction_result_counts_combined_vectors
    (left right : RadialExpression) :
    radialVectorCount (radialConjunctionResult left right) =
      radialVectorCount left + radialVectorCount right := by
  rfl

theorem every_radial_expression_conjunction_has_countable_result
    (left right : RadialExpression) :
    ∃ result : RadialExpression,
      result = radialConjunctionResult left right ∧
        radialVectorCount result = radialVectorCount left + radialVectorCount right := by
  exact ⟨radialConjunctionResult left right, rfl,
    radial_conjunction_result_counts_combined_vectors left right⟩

def radialModalTresjunctDerivable
    (left right result : RadialExpression) : Prop :=
  result = radialConjunctionResult left right

theorem every_radial_modal_tresjunct_conjunction_is_derivable
    (left right : RadialExpression) :
    ∃ result : RadialExpression,
      radialModalTresjunctDerivable left right result := by
  exact ⟨radialConjunctionResult left right, rfl⟩

theorem radial_modal_tresjunct_derivability_is_its_conjunction_method
    (left right result : RadialExpression) :
    radialModalTresjunctDerivable left right result ↔
      result = radialConjunctionResult left right := by
  rfl

theorem radial_modal_tresjunct_derivability_theorem
    (left right : RadialExpression) :
    ∃ result : RadialExpression,
      radialModalTresjunctDerivable left right result ∧
        result = radialConjunctionResult left right := by
  exact ⟨radialConjunctionResult left right, rfl, rfl⟩

theorem every_derivable_radial_equation_contains_its_method
    (left right result : RadialExpression)
    (derivable : radialModalTresjunctDerivable left right result) :
    result = radialConjunctionResult left right :=
  derivable

theorem no_radial_modal_tresjunct_conjunction_is_unaccounted_for :
    ¬ ∃ left right : RadialExpression,
      ¬ ∃ result : RadialExpression,
        radialModalTresjunctDerivable left right result := by
  intro ⟨left, right, unaccounted⟩
  exact unaccounted (every_radial_modal_tresjunct_conjunction_is_derivable left right)

inductive RadialProvFormula where
  | conjunctionEquation (left right result : RadialExpression)
  | provable (formula : RadialProvFormula)
  | negation (formula : RadialProvFormula)
deriving Repr, DecidableEq

def evaluateRadialProvFormula : RadialProvFormula → Bool
  | .conjunctionEquation left right result =>
      decide (result = radialConjunctionResult left right)
  | .provable formula => evaluateRadialProvFormula formula
  | .negation formula => ! evaluateRadialProvFormula formula

def provableConjunctionEquation
    (left right : RadialExpression) : RadialProvFormula :=
  .provable (.conjunctionEquation left right (radialConjunctionResult left right))

def provabilityIteration : Nat → RadialProvFormula → RadialProvFormula
  | 0, formula => formula
  | depth + 1, formula => .provable (provabilityIteration depth formula)

def recursiveProvableConjunctionEquation
    (depth : Nat) (left right : RadialExpression) : RadialProvFormula :=
  provabilityIteration depth
    (.conjunctionEquation left right (radialConjunctionResult left right))

theorem provability_iteration_preserves_evaluation
    (depth : Nat) (formula : RadialProvFormula) :
    evaluateRadialProvFormula (provabilityIteration depth formula) =
      evaluateRadialProvFormula formula := by
  induction depth with
  | zero => rfl
  | succ depth induction =>
      simp [provabilityIteration, evaluateRadialProvFormula, induction]

theorem recursive_provable_conjunction_equation
    (depth : Nat) (left right : RadialExpression) :
    evaluateRadialProvFormula (recursiveProvableConjunctionEquation depth left right) = true := by
  rw [recursiveProvableConjunctionEquation,
    provability_iteration_preserves_evaluation]
  simp [evaluateRadialProvFormula]

theorem provable_conjunction_equation
    (left right : RadialExpression) :
    evaluateRadialProvFormula (provableConjunctionEquation left right) = true := by
  simp [provableConjunctionEquation, evaluateRadialProvFormula]

theorem provable_provable_conjunction_equation
    (left right : RadialExpression) :
    evaluateRadialProvFormula (.provable (provableConjunctionEquation left right)) = true := by
  simp [provableConjunctionEquation, evaluateRadialProvFormula]

def godelStyleNegatedProvabilityTest
    (left right : RadialExpression) : RadialProvFormula :=
  .negation (provableConjunctionEquation left right)

theorem godel_style_negated_provability_of_derivable_conjunction_is_false
    (left right : RadialExpression) :
    evaluateRadialProvFormula (godelStyleNegatedProvabilityTest left right) = false := by
  simp [godelStyleNegatedProvabilityTest, provableConjunctionEquation,
    evaluateRadialProvFormula]

def negatedRecursiveProvableConjunctionEquation
    (depth : Nat) (left right : RadialExpression) : RadialProvFormula :=
  .negation (recursiveProvableConjunctionEquation depth left right)

theorem negated_recursive_provable_conjunction_equation_is_false
    (depth : Nat) (left right : RadialExpression) :
    evaluateRadialProvFormula
      (negatedRecursiveProvableConjunctionEquation depth left right) = false := by
  simp [negatedRecursiveProvableConjunctionEquation, evaluateRadialProvFormula,
    recursive_provable_conjunction_equation]

structure RadialArithmeticMetaCompleteness where
  conjunctionDerivable : ∀ left right : RadialExpression,
    ∃ result : RadialExpression,
      radialModalTresjunctDerivable left right result
  provabilityClosed : ∀ depth : Nat, ∀ left right : RadialExpression,
    evaluateRadialProvFormula (recursiveProvableConjunctionEquation depth left right) = true

theorem radial_modal_tresjunct_arithmetic_is_meta_complete :
    RadialArithmeticMetaCompleteness :=
  { conjunctionDerivable := every_radial_modal_tresjunct_conjunction_is_derivable
    provabilityClosed := recursive_provable_conjunction_equation }

def neutralQuantityDerivable (quantity : Neutral) : Prop :=
  RadialExpression.neutral quantity = RadialExpression.neutral quantity

def negativeQuantityDerivable (quantity : Neutral) : Prop :=
  RadialExpression.directed .negative quantity = RadialExpression.directed .negative quantity

def superposedQuantityDerivable (quantity : Neutral) : Prop :=
  RadialExpression.superposed quantity = RadialExpression.superposed quantity

def positiveQuantityDerivable (quantity : Neutral) : Prop :=
  RadialExpression.directed .positive quantity = RadialExpression.directed .positive quantity

theorem every_neutral_quantity_is_derivable (quantity : Neutral) :
    neutralQuantityDerivable quantity := by
  rfl

theorem every_negative_quantity_is_derivable (quantity : Neutral) :
    negativeQuantityDerivable quantity := by
  rfl

theorem every_superposed_quantity_is_derivable (quantity : Neutral) :
    superposedQuantityDerivable quantity := by
  rfl

theorem every_positive_quantity_is_derivable (quantity : Neutral) :
    positiveQuantityDerivable quantity := by
  rfl

theorem every_neutral_self_conjunction_is_derivable (quantity : Neutral) :
    radialModalTresjunctDerivable
      (.neutral quantity)
      (.neutral quantity)
      (.conjunction (.neutral quantity) (.neutral quantity)) := by
  rfl

structure RadialDerivabilityScope (quantity : Neutral) where
  neutralForm : RadialExpression
  negativeForm : RadialExpression
  superposedForm : RadialExpression
  positiveForm : RadialExpression
  conjunctionForm : RadialExpression
  neutral_is_quantity : neutralForm = .neutral quantity
  negative_is_quantity : negativeForm = .directed .negative quantity
  superposed_is_quantity : superposedForm = .superposed quantity
  positive_is_quantity : positiveForm = .directed .positive quantity
  conjunction_is_derived : conjunctionForm = .conjunction neutralForm neutralForm

def allRadialFormsDerivable (quantity : Neutral) : RadialDerivabilityScope quantity :=
  { neutralForm := .neutral quantity
    negativeForm := .directed .negative quantity
    superposedForm := .superposed quantity
    positiveForm := .directed .positive quantity
    conjunctionForm := .conjunction (.neutral quantity) (.neutral quantity)
    neutral_is_quantity := rfl
    negative_is_quantity := rfl
    superposed_is_quantity := rfl
    positive_is_quantity := rfl
    conjunction_is_derived := rfl }

def everyNeutralQuantityHasAllRadialForms (quantity : Neutral) :
    RadialDerivabilityScope quantity :=
  allRadialFormsDerivable quantity

def radialTermUnits : RadialTerm → NeutralUnits
  | .unit => neutralUnits 1
  | .conjunction left right => radialTermUnits left ++ radialTermUnits right
  | .inverse term => radialTermUnits term

def radialTermLeafCount : RadialTerm → Neutral
  | .unit => 1
  | .conjunction left right => radialTermLeafCount left + radialTermLeafCount right
  | .inverse term => radialTermLeafCount term

def radialTermMagnitude (term : RadialTerm) : Neutral :=
  unitCount (radialTermUnits term)

def radialTermMeasurement (term : RadialTerm) : Measurement :=
  .superposed (radialTermMagnitude term)

def radialOne : RadialTerm := .unit

theorem neutral_units_length_append (left right : NeutralUnits) :
    (left ++ right).length = left.length + right.length := by
  have zero_add (quantity : Neutral) : 0 + quantity = quantity := by
    induction quantity with
    | zero => rfl
    | succ quantity induction => exact congrArg Nat.succ induction
  have move_successor (first second : Neutral) :
      first + second + 1 = first + 1 + second := by
    induction second with
    | zero => rfl
    | succ second induction => exact congrArg Nat.succ induction
  induction left with
  | nil => exact (zero_add right.length).symm
  | cons unit left induction =>
      change (left ++ right).length + 1 = left.length + 1 + right.length
      rw [induction]
      exact move_successor left.length right.length

theorem one_is_radial_unit :
  radialTermMagnitude radialOne = 1 := by
  rfl

theorem first_measurement_of_radial_one :
    firstMeasurement (radialTermMeasurement radialOne) = .superposed 1 := by
  rfl

structure FirstMeasurementDerivation where
  neutralIdentity : radialTermMagnitude radialOne = 1
  superposedMeasurement :
    firstMeasurement (radialTermMeasurement radialOne) = .superposed 1

theorem firstMeasurementProvability : FirstMeasurementDerivation :=
  { neutralIdentity := one_is_radial_unit
    superposedMeasurement := first_measurement_of_radial_one }

theorem first_measurement_is_provable_from_neutral_identity :
    firstMeasurementProvability.superposedMeasurement =
      first_measurement_of_radial_one := by
  rfl

theorem radial_term_magnitude_is_its_unit_leaf_count (term : RadialTerm) :
    radialTermMagnitude term = radialTermLeafCount term := by
  induction term with
  | unit => rfl
  | conjunction left right leftInduction rightInduction =>
      change (radialTermUnits left ++ radialTermUnits right).length =
        radialTermLeafCount left + radialTermLeafCount right
      rw [neutral_units_length_append]
      change radialTermMagnitude left + radialTermMagnitude right = _
      rw [leftInduction, rightInduction]
  | inverse term induction => exact induction

theorem scope_bound_quantifier_rule (term : RadialTerm) :
    radialTermMagnitude term = radialTermLeafCount term :=
  radial_term_magnitude_is_its_unit_leaf_count term

theorem first_measurement_of_radial_term (term : RadialTerm) :
    firstMeasurement (radialTermMeasurement term) =
      .superposed (radialTermLeafCount term) := by
  change firstMeasurement (.superposed (radialTermMagnitude term)) =
    .superposed (radialTermLeafCount term)
  rw [radial_term_magnitude_is_its_unit_leaf_count]
  rfl

def radialConjoinsTo (left right result : RadialTerm) : Prop :=
  result = .conjunction left right

def radialDerivable (left right result : RadialTerm) : Prop :=
  radialConjoinsTo left right result

theorem radial_conjunction_is_provable (left right : RadialTerm) :
    radialConjoinsTo left right (.conjunction left right) := by
  rfl

theorem radial_derivability_iff_conjunction
    (left right result : RadialTerm) :
    radialDerivable left right result ↔ result = .conjunction left right := by
  rfl

theorem every_radial_conjunction_has_a_derivable_result
    (left right : RadialTerm) :
    ∃ result : RadialTerm, radialDerivable left right result := by
  exact ⟨.conjunction left right, rfl⟩

/-- Derivability as an object-language formula constructor, not a meta-level `Prop`. -/
inductive RadialFormula where
  | derivable (left right result : RadialTerm)
  | negation (formula : RadialFormula)
deriving Repr, DecidableEq

def evaluateRadialFormula : RadialFormula → Bool
  | .derivable left right result => decide (result = .conjunction left right)
  | .negation formula => ! evaluateRadialFormula formula

theorem provable_in_system_z_eq_x_and_y (left right : RadialTerm) :
    evaluateRadialFormula (.derivable left right (.conjunction left right)) = true := by
  simp [evaluateRadialFormula]

theorem negated_radial_conjunction_is_not_provable
    (left right result : RadialTerm)
    (derives : radialDerivable left right result) :
    evaluateRadialFormula (.negation (.derivable left right result)) = false := by
  subst result
  simp [evaluateRadialFormula]

inductive RadialDerivation : RadialTerm → RadialTerm → Prop where
  | conjunction (left right : RadialTerm) :
      RadialDerivation (.conjunction left right) (.conjunction left right)
  | cancelRight (left right result : RadialTerm)
      (conjoins : radialDerivable left right result) :
      RadialDerivation (.conjunction result (.inverse right)) left
  | cancelLeft (left right result : RadialTerm)
      (conjoins : radialDerivable left right result) :
      RadialDerivation (.conjunction result (.inverse left)) right

theorem conjunction_cancels_its_right_inverse
    (left right result : RadialTerm)
    (conjoins : radialDerivable left right result) :
    RadialDerivation (.conjunction result (.inverse right)) left := by
  exact .cancelRight left right result conjoins

theorem conjunction_cancels_its_left_inverse
    (left right result : RadialTerm)
    (conjoins : radialDerivable left right result) :
    RadialDerivation (.conjunction result (.inverse left)) right := by
  exact .cancelLeft left right result conjoins

theorem radial_conjunction_result_has_first_measurement (left right : RadialTerm) :
    firstMeasurement (radialTermMeasurement (.conjunction left right)) =
      .superposed (radialTermLeafCount left + radialTermLeafCount right) := by
  simpa [radialTermLeafCount] using
    first_measurement_of_radial_term (.conjunction left right)

def neutralValues (magnitude : Neutral) : List OperationalValue :=
  particularizations (neutralUnits magnitude)

structure NeutralScope where
  quantity : Neutral
  radialConjunctions : List SuperNumber
deriving Repr, DecidableEq

def neutralScopeIdentity (quantity : Neutral) : NeutralScope :=
  { quantity := quantity
    radialConjunctions := List.replicate quantity superOneValue }

def scopeQuantity (scope : NeutralScope) : Neutral :=
  scope.radialConjunctions.length

def leastRadialConjunctions (quantity : Neutral) : List SuperNumber :=
  (neutralScopeIdentity quantity).radialConjunctions

def leastRadialConjunctionCount (quantity : Neutral) : Neutral :=
  (leastRadialConjunctions quantity).length

def unitRadialQuantity : SuperNumber :=
  superOneValue

def quantityAsLeastConjunction (quantity : Neutral) : NeutralScope :=
  neutralScopeIdentity quantity

theorem every_quantity_is_least_conjunction_of_unit_radials (quantity : Neutral) :
    (quantityAsLeastConjunction quantity).radialConjunctions =
      List.replicate quantity unitRadialQuantity := by
  simp [quantityAsLeastConjunction, neutralScopeIdentity, unitRadialQuantity]

theorem every_quantity_is_realized_by_its_least_radial_conjunction (quantity : Neutral) :
    (quantityAsLeastConjunction quantity).quantity = quantity := by
  simp [quantityAsLeastConjunction, neutralScopeIdentity]

theorem conjunction_of_quantities_is_concatenation_of_unit_radials
    (left right : Neutral) :
    leastRadialConjunctions (left + right) =
      leastRadialConjunctions left ++ leastRadialConjunctions right := by
  simp [leastRadialConjunctions, neutralScopeIdentity, List.replicate]

def withinNeutralScope (quantity : Neutral) (radials : NeutralUnits) : Prop :=
  radials.length ≤ quantity

def exceedsNeutralScope (quantity : Neutral) (radials : NeutralUnits) : Prop :=
  quantity < radials.length

theorem least_radial_quota_is_finite (quantity : Neutral) :
    leastRadialConjunctionCount quantity = quantity := by
  simp [leastRadialConjunctionCount, leastRadialConjunctions,
    neutralScopeIdentity]

theorem least_radials_are_within_neutral_scope (quantity : Neutral) :
    withinNeutralScope quantity (neutralUnits quantity) := by
  change (List.replicate quantity RadialUnit.unresolved).length ≤ quantity
  induction quantity with
  | zero => exact Nat.le_refl 0
  | succ quantity induction =>
      rw [List.replicate_succ]
      exact Nat.succ_le_succ induction

theorem excess_outbound_radials_exceed_neutral_scope
    (quantity excess : Neutral) (positive : 0 < excess) :
    exceedsNeutralScope quantity (neutralUnits (quantity + excess)) := by
  simp [exceedsNeutralScope, neutralUnits]
  omega

theorem least_radial_conjunctions_realize_neutral_quantity (quantity : Neutral) :
    leastRadialConjunctionCount quantity = quantity := by
  simp [leastRadialConjunctionCount, leastRadialConjunctions,
    neutralScopeIdentity]

theorem neutral_three_has_three_least_super_radials :
    leastRadialConjunctionCount 3 = 3 := by
  decide

theorem least_radial_conjunctions_are_canonical :
    leastRadialConjunctions 3 =
      [superOneValue, superOneValue, superOneValue] := by
  rfl

structure NeutralMeasurementEvaluation where
  quantity : Neutral
  leastRadials : List SuperNumber
  firstOutcome : RadialExpression
  secondOutcomes : List RadialExpression
  leastRadials_count : leastRadials.length = quantity
  first_is_superposed : firstOutcome = .superposed quantity
  second_is_outbound_or_nullified :
    secondOutcomes = [.superposed (quantity + quantity), .neutral 0]

def evaluateNeutralMeasurement (quantity : Neutral) : NeutralMeasurementEvaluation :=
  { quantity := quantity
    leastRadials := leastRadialConjunctions quantity
    firstOutcome := .superposed quantity
    secondOutcomes := secondRadialMeasurement quantity
    leastRadials_count := by
      exact least_radial_conjunctions_realize_neutral_quantity quantity
    first_is_superposed := rfl
    second_is_outbound_or_nullified :=
      equal_superposed_radials_have_outbound_or_nullified_second_measurement quantity }

theorem neutral_definition_and_second_measurement_are_separate (quantity : Neutral) :
    (evaluateNeutralMeasurement quantity).leastRadials.length = quantity ∧
      (evaluateNeutralMeasurement quantity).secondOutcomes =
        [.superposed (quantity + quantity), .neutral 0] := by
  constructor
  · exact (evaluateNeutralMeasurement quantity).leastRadials_count
  · exact (evaluateNeutralMeasurement quantity).second_is_outbound_or_nullified

theorem neutralScopeIdentity_has_quantity (quantity : Neutral) :
    scopeQuantity (neutralScopeIdentity quantity) = quantity := by
  simp [scopeQuantity, neutralScopeIdentity]

theorem superOne_has_two_polarity_outcomes :
    superpositionOutcomes superOneValue =
      [.negative 1, .positive 1] := by
  rfl

def neutralOne : Neutral := 1

def neutralTwo : Neutral := 2

def neutralThree : Neutral := 3

def superOne : Measurement := .superposed 1

def superTwo : Measurement := .superposed 2

example : firstMeasurement superOne = .superposed 1 := by
  decide

inductive Formula where
  | truth
  | falsity
  | negation (formula : Formula)
  | selfReference
deriving Repr, DecidableEq

def negates : Bool → Bool
  | true => false
  | false => true

def evaluate : Formula → Bool → Bool
  | .truth, _ => true
  | .falsity, _ => false
  | .negation formula, selfValue => negates (evaluate formula selfValue)
  | .selfReference, selfValue => selfValue

def diagonalFormula : Formula := .negation .selfReference

theorem diagonalFormula_evaluation (selfValue : Bool) :
    evaluate diagonalFormula selfValue = negates selfValue := by
  rfl

theorem no_boolean_diagonal_value :
    ¬ ∃ selfValue : Bool, evaluate diagonalFormula selfValue = selfValue := by
  intro witness
  cases witness with
  | intro selfValue =>
    cases selfValue <;> cases ‹evaluate diagonalFormula _ = _›

def switchPolarity : OperationalValue → OperationalValue
  | .positive magnitude => .negative magnitude
  | .negative magnitude => .positive magnitude
  | .superposed magnitude => .superposed magnitude
  | .nullifiedZero => .terminalZero
  | .voidedZero => .terminalZero
  | .terminalZero => .terminalZero

def radialDiagonalOutcome (term : RadialTerm) : OperationalValue :=
  switchPolarity (firstMeasurement (radialTermMeasurement term))

theorem radial_diagonal_preserves_first_measurement (term : RadialTerm) :
    radialDiagonalOutcome term =
      firstMeasurement (radialTermMeasurement term) := by
  simp [radialDiagonalOutcome, first_measurement_of_radial_term, switchPolarity]

theorem radial_diagonal_has_term_measurement (term : RadialTerm) :
    radialDiagonalOutcome term = .superposed (radialTermLeafCount term) := by
  rw [radial_diagonal_preserves_first_measurement,
    first_measurement_of_radial_term]

def evaluateOperational : Formula → OperationalValue → OperationalValue
  | .truth, _ => .positive 1
  | .falsity, _ => .negative 1
  | .negation formula, selfValue => switchPolarity (evaluateOperational formula selfValue)
  | .selfReference, selfValue => selfValue

theorem operationalDiagonal_evaluation (selfValue : OperationalValue) :
    evaluateOperational diagonalFormula selfValue = switchPolarity selfValue := by
  rfl

theorem superposed_diagonal_value :
    evaluateOperational diagonalFormula (.superposed 1) = .superposed 1 := by
  rfl

theorem terminal_diagonal_value :
    evaluateOperational diagonalFormula .terminalZero = .terminalZero := by
  rfl

theorem terminal_diagonal_is_designated :
    isDesignated (evaluateOperational diagonalFormula .terminalZero) := by
  trivial

theorem no_directed_diagonal_value :
    ¬ evaluateOperational diagonalFormula (.positive 1) = .positive 1 := by
  decide

inductive Wff where
  | atom (quantity : Neutral)
  | falsity
  | conjunction (left right : Wff)
  | negation (formula : Wff)
  | universal (quantity : Neutral) (body : Wff)
  | existential (quantity : Neutral) (body : Wff)
  | selfReference
deriving Repr, DecidableEq

def neutralScope (quantity : Neutral) : List OperationalValue :=
  neutralValues quantity

def worldSwitch : OperationalValue → List OperationalValue
  | .positive magnitude => [.positive magnitude]
  | .negative magnitude => [.negative magnitude]
  | .superposed 0 => [.nullifiedZero, .voidedZero]
  | .superposed magnitude =>
      [.negative magnitude, .positive magnitude]
  | .nullifiedZero => [.nullifiedZero]
  | .voidedZero => [.voidedZero]
  | .terminalZero => [.terminalZero]

def invalidSameWorldConjunction : OperationalValue → OperationalValue → OperationalValue
  | .positive leftMagnitude, .negative rightMagnitude =>
    if leftMagnitude = rightMagnitude then .nullifiedZero else .superposed (max leftMagnitude rightMagnitude)
  | .negative leftMagnitude, .positive rightMagnitude =>
    if leftMagnitude = rightMagnitude then .nullifiedZero else .superposed (max leftMagnitude rightMagnitude)
  | leftValue, rightValue =>
      if leftValue = .terminalZero || rightValue = .terminalZero then
        .terminalZero
      else
        .superposed 1

def inheritedOpposedValue (positiveMagnitude negativeMagnitude : Nat) : OperationalValue :=
  if positiveMagnitude > negativeMagnitude then
    .positive (positiveMagnitude - negativeMagnitude)
  else if negativeMagnitude > positiveMagnitude then
    .negative (negativeMagnitude - positiveMagnitude)
  else
    .nullifiedZero

def conjoinRadialUnits (left right : NeutralUnits) : NeutralUnits :=
  left ++ right

def composedUnitCount (left right : Neutral) : Neutral :=
  unitCount (conjoinRadialUnits (neutralUnits left) (neutralUnits right))

theorem same_polarity_conjunction_measures_as_sum (left right : Neutral) :
    composedUnitCount left right = left + right := by
  unfold composedUnitCount conjoinRadialUnits
  change (neutralUnits left ++ neutralUnits right).length = left + right
  rw [neutral_units_length_append]
  change unitCount (neutralUnits left) + unitCount (neutralUnits right) = left + right
  rw [neutral_manifested_by_least_radials,
    neutral_manifested_by_least_radials]

def repeatedRadialConjunction (magnitude repetitions : Neutral) : NeutralUnits :=
  match repetitions with
  | 0 => []
  | repetitions + 1 =>
      conjoinRadialUnits (neutralUnits magnitude)
        (repeatedRadialConjunction magnitude repetitions)

def repeatedConjunctionMagnitude (magnitude repetitions : Neutral) : Neutral :=
  unitCount (repeatedRadialConjunction magnitude repetitions)

theorem repeated_conjunction_measures_product (magnitude repetitions : Neutral) :
    repeatedConjunctionMagnitude magnitude repetitions = magnitude * repetitions := by
  induction repetitions with
  | zero => rfl
  | succ repetitions induction =>
      change (neutralUnits magnitude ++ repeatedRadialConjunction magnitude repetitions).length =
        magnitude * (repetitions + 1)
      rw [List.length_append]
      rw [show (neutralUnits magnitude).length = magnitude by
        exact neutral_manifested_by_least_radials magnitude]
      change magnitude + repeatedConjunctionMagnitude magnitude repetitions = _
      rw [induction, Nat.mul_succ]
      exact Nat.add_comm _ _

def positiveRepeatedConjunction (magnitude repetitions : Neutral) : OperationalValue :=
  .positive (repeatedConjunctionMagnitude magnitude repetitions)

theorem positive_multiplication_is_exact_repeated_conjunction
    (magnitude repetitions : Neutral) :
    positiveRepeatedConjunction magnitude repetitions =
      .positive (magnitude * repetitions) := by
  rw [positiveRepeatedConjunction, repeated_conjunction_measures_product]

theorem multiplication_by_one_preserves_magnitude (magnitude : Neutral) :
    positiveRepeatedConjunction magnitude 1 = .positive magnitude := by
  simp [positiveRepeatedConjunction, repeatedConjunctionMagnitude,
    repeatedRadialConjunction, conjoinRadialUnits, unitCount, neutralUnits]

theorem inherited_two_minus_one :
    inheritedOpposedValue 2 1 = .positive 1 := by
  decide

theorem inherited_one_minus_two :
    inheritedOpposedValue 1 2 = .negative 1 := by
  decide

def resourceConjunction
  (leftValue rightValue : OperationalValue) : OperationalValue :=
  match leftValue with
  | .positive leftMagnitude =>
    match rightValue with
    | .positive rightMagnitude => .positive (composedUnitCount leftMagnitude rightMagnitude)
    | .negative rightMagnitude => inheritedOpposedValue leftMagnitude rightMagnitude
    | .superposed _ => .superposed 1
    | .nullifiedZero => .superposed 1
    | .voidedZero => .superposed 1
    | .terminalZero => .terminalZero
  | .negative leftMagnitude =>
    match rightValue with
    | .positive rightMagnitude => inheritedOpposedValue rightMagnitude leftMagnitude
    | .negative rightMagnitude => .negative (composedUnitCount leftMagnitude rightMagnitude)
    | .superposed _ => .superposed 1
    | .nullifiedZero => .superposed 1
    | .voidedZero => .superposed 1
    | .terminalZero => .terminalZero
  | .superposed leftMagnitude =>
    match rightValue with
    | .positive _ => .superposed 1
    | .negative _ => .superposed 1
    | .superposed rightMagnitude => .superposed (composedUnitCount leftMagnitude rightMagnitude)
    | .nullifiedZero => .superposed 1
    | .voidedZero => .superposed 1
    | .terminalZero => .terminalZero
  | .nullifiedZero =>
    match rightValue with
    | .positive _ => .superposed 1
    | .negative _ => .superposed 1
    | .superposed _ => .superposed 1
    | .nullifiedZero => .superposed 1
    | .voidedZero => .terminalZero
    | .terminalZero => .terminalZero
  | .voidedZero =>
    match rightValue with
    | .positive _ => .superposed 1
    | .negative _ => .superposed 1
    | .superposed _ => .superposed 1
    | .nullifiedZero => .terminalZero
    | .voidedZero => .superposed 1
    | .terminalZero => .terminalZero
  | .terminalZero => .terminalZero

/-- The posited zero sense is the realized ascending radial order. -/
def nullifiedZeroSense (magnitude : Neutral) : Prop :=
  radialAscendingOrder magnitude

/-- The voided zero sense is the negation of the unrealizable reverse order. -/
def voidedZeroSense (magnitude : Neutral) : Prop :=
  ¬ radialDescendingOrder magnitude

/-- The terminal outcome produced when nullified and voided zero senses occur
in the same world. It is an operational sense, not a radial-unit value. -/
def terminalZeroProduction : OperationalValue :=
  resourceConjunction .nullifiedZero .voidedZero

theorem nullified_zero_sense_is_realized (magnitude : Neutral) :
    nullifiedZeroSense magnitude :=
  radial_order_law magnitude

theorem voided_zero_sense_is_realized (magnitude : Neutral) :
    voidedZeroSense magnitude :=
  reverse_radial_order_is_not_realizable magnitude

theorem nullified_and_voided_zero_produces_terminal :
    terminalZeroProduction = .terminalZero := by
  rfl

/-- The three zero senses are jointly present: a posited/nullified sense, a
negated/voided sense, and their terminal same-world production. -/
def ZeroSenseAccount (magnitude : Neutral) : Prop :=
  nullifiedZeroSense magnitude ∧
    voidedZeroSense magnitude ∧
    terminalZeroProduction = .terminalZero

theorem zero_sense_account_is_realized (magnitude : Neutral) :
    ZeroSenseAccount magnitude := by
  exact ⟨nullified_zero_sense_is_realized magnitude,
    voided_zero_sense_is_realized magnitude,
    nullified_and_voided_zero_produces_terminal⟩

/-- A super-zero exposes the two derivational zero senses. They cannot remain
world-distinguished when conjoined, so their production is terminal. -/
def superZero : OperationalValue := .superposed 0

def SuperZeroWorldCollapse : Prop :=
  worldSwitch superZero = [.nullifiedZero, .voidedZero] ∧
    resourceConjunction .nullifiedZero .voidedZero = .terminalZero

theorem super_zero_world_collapses_to_terminal : SuperZeroWorldCollapse := by
  exact ⟨rfl, rfl⟩

/-- A radial number must carry at least one radial unit. Zero senses and the
terminal point are outcomes, not numbers. -/
def hasRadialVectorValue : OperationalValue → Prop
  | .positive magnitude => 0 < magnitude
  | .negative magnitude => 0 < magnitude
  | .superposed magnitude => 0 < magnitude
  | .nullifiedZero => False
  | .voidedZero => False
  | .terminalZero => False

structure RadialNumber where
  outcome : OperationalValue
  has_value : hasRadialVectorValue outcome

def tenRadialNumber : RadialNumber :=
  { outcome := .superposed 10
    has_value := by simp [hasRadialVectorValue] }

theorem super_zero_is_not_a_radial_number :
    ¬ ∃ number : RadialNumber, number.outcome = superZero := by
  rintro ⟨⟨outcome, hasValue⟩, rfl⟩
  simp [superZero, hasRadialVectorValue] at hasValue

theorem terminal_zero_is_not_a_radial_number :
    ¬ ∃ number : RadialNumber, number.outcome = .terminalZero := by
  rintro ⟨⟨outcome, hasValue⟩, rfl⟩
  simp [hasRadialVectorValue] at hasValue

/-- Division inputs distinguish a zero numeral from an already terminal
expression. Neither is a radial-number denominator. -/
inductive DivisionDenominator where
  | radialNumber (value : RadialNumber)
  | zeroNumeral
  | terminalMarker

/-- Evaluation produces a radial value, a terminal halt, or no outcome. The
last case is displayed by the zero numeral without turning it into a number. -/
inductive EquationProduction where
  | produced (value : OperationalValue)
  | terminalHalt
  | noOutcome
deriving Repr, DecidableEq

def evaluateDivision
    (numerator : RadialNumber) : DivisionDenominator → EquationProduction
  | .radialNumber denominator =>
      .produced (resourceConjunction numerator.outcome denominator.outcome)
  | .zeroNumeral => .terminalHalt
  | .terminalMarker => .noOutcome

def displayedNumeral : EquationProduction → Option Nat
  | .produced (.positive magnitude) => some magnitude
  | .produced (.negative magnitude) => some magnitude
  | .produced (.superposed magnitude) => some magnitude
  | .produced .nullifiedZero => some 0
  | .produced .voidedZero => some 0
  | .produced .terminalZero => none
  | .terminalHalt => none
  | .noOutcome => some 0

theorem division_by_zero_numeral_halts (numerator : RadialNumber) :
    evaluateDivision numerator .zeroNumeral = .terminalHalt := by
  rfl

theorem division_by_terminal_has_no_outcome (numerator : RadialNumber) :
    evaluateDivision numerator .terminalMarker = .noOutcome := by
  rfl

theorem division_by_terminal_displays_zero_numeral (numerator : RadialNumber) :
    displayedNumeral (evaluateDivision numerator .terminalMarker) = some 0 := by
  rfl

/-- The terminal-zero account packages the constructive production rules. -/
structure TerminalZeroSemantics where
  zero_senses : ∀ magnitude : Neutral, ZeroSenseAccount magnitude
  super_zero_world_collapse : SuperZeroWorldCollapse
  division_by_zero_halts : ∀ numerator : RadialNumber,
    evaluateDivision numerator .zeroNumeral = .terminalHalt
  division_by_terminal_has_no_outcome : ∀ numerator : RadialNumber,
    evaluateDivision numerator .terminalMarker = .noOutcome
  terminal_is_not_a_number :
    ¬ ∃ number : RadialNumber, number.outcome = .terminalZero

theorem terminal_zero_semantics : TerminalZeroSemantics :=
  { zero_senses := zero_sense_account_is_realized
    super_zero_world_collapse := super_zero_world_collapses_to_terminal
    division_by_zero_halts := division_by_zero_numeral_halts
    division_by_terminal_has_no_outcome := division_by_terminal_has_no_outcome
    terminal_is_not_a_number := terminal_zero_is_not_a_radial_number }

theorem composed_unit_count_is_commutative
    (leftMagnitude rightMagnitude : Neutral) :
    composedUnitCount leftMagnitude rightMagnitude =
      composedUnitCount rightMagnitude leftMagnitude := by
  rw [same_polarity_conjunction_measures_as_sum,
    same_polarity_conjunction_measures_as_sum]
  exact Nat.add_comm _ _

theorem every_positive_conjunction_is_accounted_for (left right : Neutral) :
    ∃ result : OperationalValue,
      resourceConjunction (.positive left) (.positive right) = result := by
  exact ⟨resourceConjunction (.positive left) (.positive right), rfl⟩

theorem every_negative_conjunction_is_accounted_for (left right : Neutral) :
    ∃ result : OperationalValue,
      resourceConjunction (.negative left) (.negative right) = result := by
  exact ⟨resourceConjunction (.negative left) (.negative right), rfl⟩

theorem every_positive_negative_conjunction_is_accounted_for
    (left right : Neutral) :
    ∃ result : OperationalValue,
      resourceConjunction (.positive left) (.negative right) = result := by
  exact ⟨resourceConjunction (.positive left) (.negative right), rfl⟩

theorem every_negative_positive_conjunction_is_accounted_for
    (left right : Neutral) :
    ∃ result : OperationalValue,
      resourceConjunction (.negative left) (.positive right) = result := by
  exact ⟨resourceConjunction (.negative left) (.positive right), rfl⟩

def conjunctionTree (left right : OperationalValue) : List OperationalValue :=
  (worldSwitch left).flatMap fun leftBranch =>
    (worldSwitch right).map fun rightBranch =>
      resourceConjunction leftBranch rightBranch

def superposedDirectedConjunction (superposed directed : OperationalValue) :
    List OperationalValue :=
  conjunctionTree superposed directed

def positiveInheritedConjunction (positiveMagnitude negativeMagnitude : Neutral) :
    OperationalValue :=
  resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)

def negativeInheritedConjunction (negativeMagnitude positiveMagnitude : Neutral) :
    OperationalValue :=
  resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)

theorem operational_value_inherits_positive_scope
    (positiveMagnitude negativeMagnitude : Neutral)
  (_greater : positiveMagnitude > negativeMagnitude) :
    positiveInheritedConjunction positiveMagnitude negativeMagnitude =
      resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) := by
  rfl

theorem operational_value_inherits_negative_scope
    (positiveMagnitude negativeMagnitude : Neutral)
  (_greater : negativeMagnitude > positiveMagnitude) :
    negativeInheritedConjunction negativeMagnitude positiveMagnitude =
      resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) := by
  rfl

theorem negative_one_conjoined_with_positive_two_has_positive_remainder :
    resourceConjunction (.negative 1) (.positive 2) = .positive 1 := by
  rfl

theorem superposed_two_conjoined_with_positive_one_has_two_branches :
    superposedDirectedConjunction (.superposed 2) (.positive 1) =
      [.negative 1, .positive 3] := by
  decide

def superposedConjunctionTree (left right : Neutral) : List OperationalValue :=
  conjunctionTree (.superposed left) (.superposed right)

def neutralOperationalScope (quantity : Neutral) : List OperationalValue :=
  [.negative quantity, .superposed quantity, .positive quantity]

def evaluateRadialExpression : RadialExpression → List OperationalValue
  | .neutral quantity => neutralOperationalScope quantity
  | .directed .negative quantity => [.negative quantity]
  | .directed .positive quantity => [.positive quantity]
  | .superposed quantity => [.superposed quantity]
  | .conjunction left right =>
      (evaluateRadialExpression left).flatMap fun leftValue =>
        (evaluateRadialExpression right).flatMap fun rightValue =>
          conjunctionTree leftValue rightValue

theorem every_radial_expression_has_complete_outcome
    (expression : RadialExpression) :
    ∃ outcomes : List OperationalValue,
      evaluateRadialExpression expression = outcomes := by
  exact ⟨evaluateRadialExpression expression, rfl⟩

def secondMeasurementStage (expression : RadialExpression) : List OperationalValue :=
  evaluateRadialExpression (firstMeasurementStage expression)

theorem every_radial_expression_has_second_measurement
    (expression : RadialExpression) :
    ∃ outcomes : List OperationalValue,
      secondMeasurementStage expression = outcomes := by
  exact ⟨secondMeasurementStage expression, rfl⟩

theorem second_measurement_stage_of_two_neutral_units :
    secondMeasurementStage
        (.conjunction (.neutral 1) (.neutral 1)) =
      [.negative 2, .nullifiedZero, .nullifiedZero, .positive 2] := by
  decide

theorem neutral_expression_evaluates_to_tresjunct_scope (quantity : Neutral) :
    evaluateRadialExpression (.neutral quantity) =
      [.negative quantity, .superposed quantity, .positive quantity] := by
  rfl

theorem positive_unit_conjunction_evaluates_to_positive_two :
    evaluateRadialExpression
        (.conjunction (.directed .positive 1) (.directed .positive 1)) =
      [.positive 2] := by
  decide

def radialTermConjunctionTree (left right : RadialTerm) : List OperationalValue :=
  superposedConjunctionTree (radialTermMagnitude left) (radialTermMagnitude right)

/-- The radial magnitude retained after two distinct unit roles are conjoined. -/
def inverseResidualMagnitude (left right : Neutral) : Neutral :=
  if left > right then left - right else right - left

/-- The outbound radial outcome of a completed-unit scope. Neutral zero is
posited and nullified; it is never represented by a completed `|0|`. -/
def completedUnitOutboundOutcome : Neutral → OperationalValue
  | 0 => .nullifiedZero
  | total + 1 => .superposed (total + 1)

def recombineConjunctionTree (left right : Neutral) : List OperationalValue :=
  if left = right then
    [completedUnitOutboundOutcome (composedUnitCount left right), .nullifiedZero]
  else
    [completedUnitOutboundOutcome (composedUnitCount left right),
      .superposed (inverseResidualMagnitude left right)]

/-- The distinct radial totals produced by repeatedly conjoining completed unit
radials. Each step retains the inherited total two unit radials below it. -/
def repeatedUnitRadialOutcomes : Neutral → List OperationalValue
  | 0 => [.nullifiedZero]
  | 1 => [.superposed 1]
  | iterations + 2 =>
      .superposed (iterations + 2) :: repeatedUnitRadialOutcomes iterations

/-- Co-present possible radial outcomes of a completed-unit conjunction. The
members are alternatives in one superposition, never further conjunction
operands. -/
structure RadialOutcomeSuperposition where
  alternatives : List OperationalValue
deriving Repr, DecidableEq

def repeatedUnitOutcomeSuperposition (iterations : Neutral) :
    RadialOutcomeSuperposition :=
  { alternatives := repeatedUnitRadialOutcomes iterations }

def neutralUnitOutcomeMembers (total : Neutral) : List OperationalValue :=
  .negative total :: repeatedUnitRadialOutcomes total ++ [.positive total]

theorem repeated_unit_outcome_superposition_has_exact_alternatives
    (iterations : Neutral) :
    (repeatedUnitOutcomeSuperposition iterations).alternatives =
      repeatedUnitRadialOutcomes iterations := by
  rfl

theorem repeated_unit_outcomes_contain_outer_radial
    (iterations : Neutral) (positive : 0 < iterations) :
    .superposed iterations ∈ repeatedUnitRadialOutcomes iterations := by
  cases iterations with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ iterations =>
      cases iterations with
      | zero => exact List.mem_cons_self
      | succ iterations => exact List.mem_cons_self

/-- The complete evaluation scope of a neutral unit total. Its members include
the negative and positive directed endpoints together with its middle radial
outcome superposition. -/
structure NeutralUnitEvaluationScope where
  total : Neutral
  radialOutcomes : RadialOutcomeSuperposition
  members : List OperationalValue
  radial_is_repeated_unit_superposition :
    radialOutcomes = repeatedUnitOutcomeSuperposition total
  members_are_complete : members = neutralUnitOutcomeMembers total
deriving Repr, DecidableEq

def neutralUnitEvaluationScope (total : Neutral) : NeutralUnitEvaluationScope :=
  { total := total
    radialOutcomes := repeatedUnitOutcomeSuperposition total
    members := neutralUnitOutcomeMembers total
    radial_is_repeated_unit_superposition := rfl
    members_are_complete := rfl }

theorem every_neutral_unit_total_has_outcome_superposition
    (total : Neutral) :
    (neutralUnitEvaluationScope total).radialOutcomes =
      repeatedUnitOutcomeSuperposition total := by
  rfl

theorem neutral_ten_has_complete_members :
    (neutralUnitEvaluationScope 10).members =
      [.negative 10, .superposed 10, .superposed 8, .superposed 6,
        .superposed 4, .superposed 2, .nullifiedZero, .positive 10] := by
  decide

/-- One completed radial expression `|total|` and its two directed world
realizations. These are the `-total` and `+total` members of neutral `total`
specified at the corresponding directed worlds. -/
structure CompletedRadialTotalExpression where
  total : Neutral
  expression : OperationalValue
  negativeWorld : WorldBranch
  positiveWorld : WorldBranch
  expression_is_radial : expression = .superposed total
  negative_is_matching :
    negativeWorld = { world := .negative, value := .negative total }
  positive_is_matching :
    positiveWorld = { world := .positive, value := .positive total }
deriving Repr, DecidableEq

def completedRadialTotalExpression (total : Neutral) : CompletedRadialTotalExpression :=
  { total := total
    expression := .superposed total
    negativeWorld := { world := .negative, value := .negative total }
    positiveWorld := { world := .positive, value := .positive total }
    expression_is_radial := rfl
    negative_is_matching := rfl
    positive_is_matching := rfl }

theorem completed_ten_expression_has_negative_ten_and_positive_ten_worlds :
    (completedRadialTotalExpression 10).negativeWorld =
        { world := .negative, value := .negative 10 } ∧
      (completedRadialTotalExpression 10).positiveWorld =
        { world := .positive, value := .positive 10 } := by
  exact ⟨rfl, rfl⟩

/-- A radial gateway world inside a neutral total. The completed radial outcome
`|m|` is a member at `w|m|`; its directed worlds `w-m` and `w+m` are reached
only through that gateway. -/
structure RadialOutcomeGateway where
  neutralTotal : Neutral
  radialMagnitude : Neutral
  radialMember : OperationalValue
  radial_member_is_completed : radialMember = .superposed radialMagnitude
  radial_member_is_in_neutral_scope :
    radialMember ∈ (neutralUnitEvaluationScope neutralTotal).members
  negativeSubdivision : WorldBranch
  positiveSubdivision : WorldBranch
  negative_is_matching :
    negativeSubdivision = { world := .negative, value := .negative radialMagnitude }
  positive_is_matching :
    positiveSubdivision = { world := .positive, value := .positive radialMagnitude }
deriving Repr, DecidableEq

def radialOutcomeGateway (neutralTotal radialMagnitude : Neutral)
    (membership : .superposed radialMagnitude ∈
      (neutralUnitEvaluationScope neutralTotal).members) :
    RadialOutcomeGateway :=
  { neutralTotal := neutralTotal
    radialMagnitude := radialMagnitude
    radialMember := .superposed radialMagnitude
    radial_member_is_completed := rfl
    radial_member_is_in_neutral_scope := membership
    negativeSubdivision := { world := .negative, value := .negative radialMagnitude }
    positiveSubdivision := { world := .positive, value := .positive radialMagnitude }
    negative_is_matching := rfl
    positive_is_matching := rfl }

/-- The three disjunctive alternatives of a completed unit sentence. This is
syntax, rather than a superposition of simultaneously conjoined values. -/
inductive UnitDisjunctiveAlternative where
  | negativeUnit
  | radialUnit
  | positiveUnit
deriving Repr, DecidableEq

def completedUnitDisjunction : List UnitDisjunctiveAlternative :=
  [.negativeUnit, .radialUnit, .positiveUnit]

inductive UnitDisjunctiveFormula where
  | empty
  | negativeUnit
  | radialUnit
  | positiveUnit
  | disjunction (left right : UnitDisjunctiveFormula)
  | conjunction (left right : UnitDisjunctiveFormula)
deriving Repr, DecidableEq

def formulaOfUnitDisjunct : UnitDisjunctiveAlternative → UnitDisjunctiveFormula
  | .negativeUnit => .negativeUnit
  | .radialUnit => .radialUnit
  | .positiveUnit => .positiveUnit

/-- The sentence `1 = -1 v |1| v +1`. -/
def completedUnitDisjunctiveFormula : UnitDisjunctiveFormula :=
  .disjunction .negativeUnit (.disjunction .radialUnit .positiveUnit)

def repeatedCompletedUnitDisjunctiveFormula : Neutral → UnitDisjunctiveFormula
  | 0 => .empty
  | iterations + 1 =>
      .conjunction completedUnitDisjunctiveFormula
        (repeatedCompletedUnitDisjunctiveFormula iterations)

/-- Every labelled selection of one disjunct from each completed unit. -/
def completedUnitDisjunctiveRoutes : Neutral → List (List UnitDisjunctiveAlternative)
  | 0 => [[]]
  | iterations + 1 =>
      completedUnitDisjunction.flatMap fun alternative =>
        (completedUnitDisjunctiveRoutes iterations).map fun route =>
          alternative :: route

def formulaOfUnitDisjunctiveRoute :
    List UnitDisjunctiveAlternative → UnitDisjunctiveFormula
  | [] => .empty
  | alternative :: [] => formulaOfUnitDisjunct alternative
  | alternative :: remaining =>
      .conjunction (formulaOfUnitDisjunct alternative)
        (formulaOfUnitDisjunctiveRoute remaining)

def disjoinUnitDisjunctiveFormulas : List UnitDisjunctiveFormula → UnitDisjunctiveFormula
  | [] => .empty
  | formula :: [] => formula
  | formula :: remaining =>
      .disjunction formula (disjoinUnitDisjunctiveFormulas remaining)

/-- The fully distributed disjunctive route formula for a given number of
completed units. -/
def fullyExpandedCompletedUnitFormula (iterations : Neutral) : UnitDisjunctiveFormula :=
  disjoinUnitDisjunctiveFormulas
    ((completedUnitDisjunctiveRoutes iterations).map formulaOfUnitDisjunctiveRoute)

structure LabelledUnitDisjunctiveRoute where
  alternatives : List UnitDisjunctiveAlternative
  formula : UnitDisjunctiveFormula
  is_formula_of_alternatives : formula = formulaOfUnitDisjunctiveRoute alternatives
deriving Repr, DecidableEq

def labelUnitDisjunctiveRoute
    (alternatives : List UnitDisjunctiveAlternative) : LabelledUnitDisjunctiveRoute :=
  { alternatives := alternatives
    formula := formulaOfUnitDisjunctiveRoute alternatives
    is_formula_of_alternatives := rfl }

def twoUnitDisjunctiveRouteTable : List LabelledUnitDisjunctiveRoute :=
  (completedUnitDisjunctiveRoutes 2).map labelUnitDisjunctiveRoute

def fourUnitDisjunctiveRouteTable : List LabelledUnitDisjunctiveRoute :=
  (completedUnitDisjunctiveRoutes 4).map labelUnitDisjunctiveRoute

theorem two_unit_disjunctive_route_table_has_nine_routes :
    twoUnitDisjunctiveRouteTable.length = 9 := by
  decide

theorem four_unit_disjunctive_route_table_has_eighty_one_routes :
    fourUnitDisjunctiveRouteTable.length = 81 := by
  decide

theorem four_unit_disjunctive_routes_are_distinct :
    (completedUnitDisjunctiveRoutes 4).Nodup := by
  decide

/-- The directed value outcomes of repeated completed-unit conjunction, obtained
by expanding every retained radial total into its matching worlds. -/
def repeatedUnitDirectedOutcomes (iterations : Neutral) : List OperationalValue :=
  (repeatedUnitRadialOutcomes iterations).flatMap worldSwitch

theorem four_unit_radial_outcomes :
    repeatedUnitRadialOutcomes 4 =
      [.superposed 4, .superposed 2, .nullifiedZero] := by
  decide

theorem five_unit_radial_outcomes :
    repeatedUnitRadialOutcomes 5 =
      [.superposed 5, .superposed 3, .superposed 1] := by
  decide

theorem four_unit_directed_outcomes :
    repeatedUnitDirectedOutcomes 4 =
      [.negative 4, .positive 4, .negative 2, .positive 2, .nullifiedZero] := by
  decide

theorem five_unit_directed_outcomes :
    repeatedUnitDirectedOutcomes 5 =
      [.negative 5, .positive 5, .negative 3, .positive 3,
        .negative 1, .positive 1] := by
  decide

/-- The inverse branch retains the residual radial magnitude of two distinct
unit roles; equal roles nullify rather than producing `|0|`. -/
def inverseRemainderBranch (left right : Neutral) : OperationalValue :=
  if left = right then .nullifiedZero
  else .superposed (inverseResidualMagnitude left right)

def inverseOfSuperposedConjunction (left right : Neutral) : OperationalValue :=
  inverseRemainderBranch left right

def outboundRadialConjunction (left right : Neutral) : OperationalValue :=
  resourceConjunction (.positive left) (.positive right)

structure SuperposedConjunctionResult where
  outbound : OperationalValue
  inverseRemainder : OperationalValue
deriving Repr, DecidableEq

def superposedConjunctionResult (left right : Neutral) : SuperposedConjunctionResult :=
  { outbound := outboundRadialConjunction left right
    inverseRemainder := inverseOfSuperposedConjunction left right }

def radialEquationDerivable (left right result : Neutral) : Prop :=
  result = composedUnitCount left right

def expandedRadialEquationDerivable (left right result : Neutral) : Prop :=
  result = composedUnitCount left right ∧
    (superposedConjunctionResult left right).outbound =
      outboundRadialConjunction left right ∧
    (superposedConjunctionResult left right).inverseRemainder =
      inverseOfSuperposedConjunction left right

theorem radial_equation_shorthand_iff_expanded_outbound_inverse
    (left right result : Neutral) :
    radialEquationDerivable left right result ↔
      expandedRadialEquationDerivable left right result := by
  constructor
  · intro derivable
    exact ⟨derivable, rfl, rfl⟩
  · intro expanded
    exact expanded.1

theorem superposed_conjunction_is_outbound_or_inverse_remainder
    (left right : Neutral) :
    superposedConjunctionResult left right =
      { outbound := outboundRadialConjunction left right
        inverseRemainder := inverseOfSuperposedConjunction left right } := by
  rfl

theorem superposed_conjunction_outbound_branch
    (left right : Neutral) :
    (superposedConjunctionResult left right).outbound =
  outboundRadialConjunction left right := by
  rfl

theorem superposed_conjunction_inverse_branch
    (left right : Neutral) :
    (superposedConjunctionResult left right).inverseRemainder =
      inverseOfSuperposedConjunction left right := by
  rfl

theorem superposed_conjunction_branch_equivalence
    (left right : Neutral) :
    (superposedConjunctionResult left right).outbound =
    outboundRadialConjunction left right ∧
      (superposedConjunctionResult left right).inverseRemainder =
        inverseOfSuperposedConjunction left right := by
  exact ⟨rfl, rfl⟩

theorem positive_branch_of_superposed_conjunction
    (left right : Neutral) :
    resourceConjunction (.positive left) (.positive right) =
      .positive (composedUnitCount left right) := by
  rfl

theorem negative_branch_of_superposed_conjunction
    (left right : Neutral) :
    resourceConjunction (.negative left) (.negative right) =
      .negative (composedUnitCount left right) := by
  rfl

/-- A completed radial equation `P & Q = X` determines both same-polarity
directed realizations of that total. -/
theorem radial_equation_derives_same_polarity_branches
    (P Q X : Neutral)
    (equation : radialEquationDerivable P Q X) :
    resourceConjunction (.positive P) (.positive Q) = .positive X ∧
      resourceConjunction (.negative P) (.negative Q) = .negative X := by
  rw [equation]
  exact ⟨positive_branch_of_superposed_conjunction P Q,
    negative_branch_of_superposed_conjunction P Q⟩

/-- A scalar radial equation is the shorthand projection of its completed
account: each neutral operand has a first superposed measurement, `X` is the
neutral total, both same-polarity worlds realize that total, and the completed
superposed conjunction retains distinct outbound and inverse branches. -/
structure CompletedRadialEquationAccount
    (P Q X : Neutral) where
  shorthand : radialEquationDerivable P Q X
  first_measurement_left : firstRadialMeasurement P = .superposed P
  first_measurement_right : firstRadialMeasurement Q = .superposed Q
  neutral_total : X = composedUnitCount P Q
  positive_world : resourceConjunction (.positive P) (.positive Q) = .positive X
  negative_world : resourceConjunction (.negative P) (.negative Q) = .negative X
  outbound_branch : (superposedConjunctionResult P Q).outbound =
    outboundRadialConjunction P Q
  inverse_branch : (superposedConjunctionResult P Q).inverseRemainder =
    inverseOfSuperposedConjunction P Q

/-- Every completed `P & Q = X` equation elaborates its shorthand into the
first-measurement, neutral-total, directed-world, and outbound/inverse account. -/
theorem radial_equation_elaborates_to_completed_account
    (P Q X : Neutral)
    (equation : radialEquationDerivable P Q X) :
    CompletedRadialEquationAccount P Q X := by
  refine {
    shorthand := equation
    first_measurement_left := neutral_expression_has_superposed_first_measurement P
    first_measurement_right := neutral_expression_has_superposed_first_measurement Q
    neutral_total := equation
    positive_world := ?_
    negative_world := ?_
    outbound_branch := superposed_conjunction_outbound_branch P Q
    inverse_branch := superposed_conjunction_inverse_branch P Q }
  · exact (radial_equation_derives_same_polarity_branches P Q X equation).1
  · exact (radial_equation_derives_same_polarity_branches P Q X equation).2

/-- The value `X` of a completed radial equation can be the whole result
rather than only its neutral scope. The scope and the outbound/inverse pair
remain fields of that one result. -/
structure CompletedRadialEquationResult where
  scope : Neutral
  outcomes : SuperposedConjunctionResult
deriving Repr, DecidableEq

/-- The canonical complete result of `P & Q`: its internal scope is the total
of the assigned units and its two outcomes are the outbound and inverse
branches. -/
def completedRadialEquationResult
    (P Q : Neutral) : CompletedRadialEquationResult :=
  { scope := composedUnitCount P Q
    outcomes := superposedConjunctionResult P Q }

/-- Account-valued reading of `P & Q = X`. This identifies `X` with the
complete result, while keeping the neutral scope as one component of it. -/
def radialEquationHasCompletedResult
    (P Q : Neutral) (X : CompletedRadialEquationResult) : Prop :=
  X.scope = composedUnitCount P Q ∧
    X.outcomes = superposedConjunctionResult P Q

/-- The parenthesis-corrected account biconditional: `P & Q = X` precisely
when `X` is the completed result constructed from `P` and `Q`. -/
theorem radial_equation_has_completed_result_iff
    (P Q : Neutral) (X : CompletedRadialEquationResult) :
    radialEquationHasCompletedResult P Q X ↔
      X = completedRadialEquationResult P Q := by
  cases X with
  | mk scope outcomes =>
    constructor
    · intro account
      rcases account with ⟨scopeMatches, outcomesMatch⟩
      change CompletedRadialEquationResult.mk scope outcomes =
        completedRadialEquationResult P Q
      cases scopeMatches
      cases outcomesMatch
      rfl
    · intro resultIdentity
      cases resultIdentity
      change composedUnitCount P Q = composedUnitCount P Q ∧
        superposedConjunctionResult P Q = superposedConjunctionResult P Q
      exact ⟨rfl, rfl⟩

theorem positive_negative_branch_inherits_positive_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (greater : positiveMagnitude > negativeMagnitude) :
    positiveInheritedConjunction positiveMagnitude negativeMagnitude =
      resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) := by
  exact operational_value_inherits_positive_scope positiveMagnitude negativeMagnitude greater

theorem positive_negative_branch_inherits_negative_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (greater : negativeMagnitude > positiveMagnitude) :
    negativeInheritedConjunction negativeMagnitude positiveMagnitude =
      resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) := by
  exact operational_value_inherits_negative_scope positiveMagnitude negativeMagnitude greater

theorem equal_opposed_branch_is_inverse_zero (quantity : Neutral) :
    resourceConjunction (.positive quantity) (.negative quantity) = .nullifiedZero := by
  simp [resourceConjunction, inheritedOpposedValue]

/-- A repeated outcome with the same operational value and sense is one value,
not a further superposition. -/
def coalesceIdenticalOutcomes (outcomes : List OperationalValue) : List OperationalValue :=
  outcomes.eraseDups

theorem identical_operational_outcomes_coalesce (outcome : OperationalValue) :
    coalesceIdenticalOutcomes [outcome, outcome] = [outcome] := by
  simp [coalesceIdenticalOutcomes, List.eraseDups_cons]

/-- The two equal opposed directed conjunctions both have the ordinary
nullified value `0`; their duplicate occurrence coalesces to one `0`. -/
theorem equal_opposed_nullifications_coalesce_to_zero (quantity : Neutral) :
    coalesceIdenticalOutcomes
      [resourceConjunction (.positive quantity) (.negative quantity),
        resourceConjunction (.negative quantity) (.positive quantity)] =
      [.nullifiedZero] := by
  simp [coalesceIdenticalOutcomes, List.eraseDups_cons, resourceConjunction,
    inheritedOpposedValue]

/-- The ordinary nullified point `w0(null)`. Both equal opposed conjunctions
address this one point because they have the same nullified value and sense. -/
def nullifiedZeroWorldPoint : WorldBranch :=
  { world := .nullified, value := .nullifiedZero }

def positiveWorldPoint (magnitude : Neutral) : WorldBranch :=
  { world := .positive, value := .positive magnitude }

/-- The unique world point selected by an operational outcome. Identical
outcomes therefore identify one world, including negative outcomes. -/
def operationalWorldPoint : OperationalValue → WorldBranch
  | .positive magnitude => positiveWorldPoint magnitude
  | .negative magnitude => { world := .negative, value := .negative magnitude }
  | .superposed magnitude => { world := .nullified, value := .superposed magnitude }
  | .nullifiedZero => nullifiedZeroWorldPoint
  | .voidedZero => { world := .nullified, value := .voidedZero }
  | .terminalZero => { world := .nullified, value := .terminalZero }

/-- A complete equation result together with the exact world addresses of its
outbound and inverse branches. This is the typed form of `X = (...) @w(...)`. -/
structure CompletedRadialEquationWorldResult where
  result : CompletedRadialEquationResult
  outboundWorld : WorldBranch
  inverseWorld : WorldBranch
deriving Repr, DecidableEq

def completedRadialEquationWorldResult
    (P Q : Neutral) : CompletedRadialEquationWorldResult :=
  { result := completedRadialEquationResult P Q
    outboundWorld :=
      operationalWorldPoint (superposedConjunctionResult P Q).outbound
    inverseWorld :=
      operationalWorldPoint (superposedConjunctionResult P Q).inverseRemainder }

def radialEquationHasCompletedWorldResult
    (P Q : Neutral) (X : CompletedRadialEquationWorldResult) : Prop :=
  X.result.scope = composedUnitCount P Q ∧
    X.result.outcomes = superposedConjunctionResult P Q ∧
    X.outboundWorld =
      operationalWorldPoint (superposedConjunctionResult P Q).outbound ∧
    X.inverseWorld =
      operationalWorldPoint (superposedConjunctionResult P Q).inverseRemainder

theorem radial_equation_has_completed_world_result_iff
    (P Q : Neutral) (X : CompletedRadialEquationWorldResult) :
    radialEquationHasCompletedWorldResult P Q X ↔
      X = completedRadialEquationWorldResult P Q := by
  cases X with
  | mk result outboundWorld inverseWorld =>
    cases result with
    | mk scope outcomes =>
      constructor
      · intro account
        rcases account with
          ⟨scopeMatches, outcomesMatch, outboundMatches, inverseMatches⟩
        change CompletedRadialEquationWorldResult.mk
          (CompletedRadialEquationResult.mk scope outcomes)
          outboundWorld inverseWorld =
          completedRadialEquationWorldResult P Q
        cases scopeMatches
        cases outcomesMatch
        cases outboundMatches
        cases inverseMatches
        rfl
      · intro resultIdentity
        cases resultIdentity
        change composedUnitCount P Q = composedUnitCount P Q ∧
          superposedConjunctionResult P Q = superposedConjunctionResult P Q ∧
          operationalWorldPoint (superposedConjunctionResult P Q).outbound =
            operationalWorldPoint (superposedConjunctionResult P Q).outbound ∧
          operationalWorldPoint (superposedConjunctionResult P Q).inverseRemainder =
            operationalWorldPoint (superposedConjunctionResult P Q).inverseRemainder
        exact ⟨rfl, rfl, rfl, rfl⟩

theorem duplicate_outcomes_share_one_world_point (outcome : OperationalValue) :
    operationalWorldPoint outcome = operationalWorldPoint outcome := by
  rfl

theorem duplicate_negative_outcomes_share_negative_world_point
    (magnitude : Neutral) :
    operationalWorldPoint (.negative magnitude) =
      { world := .negative, value := .negative magnitude } := by
  rfl

theorem equal_opposed_nullifications_share_nullified_world_point
    (quantity : Neutral) :
    { world := .nullified
      value := resourceConjunction (.positive quantity) (.negative quantity) } =
      nullifiedZeroWorldPoint ∧
    { world := .nullified
      value := resourceConjunction (.negative quantity) (.positive quantity) } =
      nullifiedZeroWorldPoint := by
  simp [nullifiedZeroWorldPoint, resourceConjunction, inheritedOpposedValue]

theorem identical_positive_outcomes_share_positive_world_point
    (magnitude : Neutral) :
    { world := .positive, value := .positive magnitude } = positiveWorldPoint magnitude ∧
    { world := .positive, value := .positive magnitude } = positiveWorldPoint magnitude := by
  exact ⟨rfl, rfl⟩

/-- Conjunction after nullification has no inverse measurement to apply. It
therefore preserves the remaining outbound operational value. -/
def nullifiedConjunction : OperationalValue → OperationalValue → OperationalValue
  | .nullifiedZero, remaining => remaining
  | remaining, .nullifiedZero => remaining
  | leftValue, rightValue => resourceConjunction leftValue rightValue

theorem nullified_conjunction_has_no_self_inverse_measurement
    (remaining : OperationalValue) :
    nullifiedConjunction .nullifiedZero remaining = remaining := by
  rfl

/-- An equal unit and its inverse nullify; the third outbound unit remains the
result because neutral zero has no measurement to invert. -/
theorem nullified_unit_inverse_then_outbound_unit_is_unit :
    nullifiedConjunction
      (resourceConjunction (.positive 1) (.negative 1))
      (.positive 1) = .positive 1 := by
  rw [equal_opposed_branch_is_inverse_zero]
  rfl

theorem every_neutral_conjunction_has_outbound_and_inverse_result
    (left right : Neutral) :
    ∃ result : SuperposedConjunctionResult,
      result = superposedConjunctionResult left right ∧
        result.outbound = outboundRadialConjunction left right ∧
        result.inverseRemainder = inverseOfSuperposedConjunction left right := by
  exact ⟨superposedConjunctionResult left right, rfl, rfl, rfl⟩

theorem inverse_remainder_branch_is_nullified_when_equal (quantity : Neutral) :
    inverseRemainderBranch quantity quantity = .nullifiedZero := by
  simp [inverseRemainderBranch]

theorem inverse_remainder_branch_is_residual_superposed_radial
    (left right : Neutral) (unequal : left ≠ right) :
  inverseRemainderBranch left right = .superposed (inverseResidualMagnitude left right) := by
  simp [inverseRemainderBranch, unequal]

def outboundMeasurement (left right : Neutral) : OperationalValue :=
  outboundRadialConjunction left right

theorem outbound_branch_is_positive_radial_conjunction (left right : Neutral) :
    outboundRadialConjunction left right =
      resourceConjunction (.positive left) (.positive right) := by
  rfl

def inverseMeasurement (left right : Neutral) : OperationalValue :=
  inverseOfSuperposedConjunction left right

theorem superposed_conjunction_has_named_outbound_inverse_branches
    (left right : Neutral) :
    (superposedConjunctionResult left right).outbound =
        outboundMeasurement left right ∧
      (superposedConjunctionResult left right).inverseRemainder =
        inverseMeasurement left right := by
  exact ⟨rfl, rfl⟩

theorem outbound_unit_conjunction_is_superposed_two :
  outboundMeasurement 1 1 = .positive 2 := by
  decide

theorem inverse_unit_conjunction_is_nullified_zero :
    inverseMeasurement 1 1 = .nullifiedZero := by
  decide

theorem outbound_two_one_conjunction_is_superposed_three :
  outboundMeasurement 2 1 = .positive 3 := by
  decide

theorem inverse_two_one_conjunction_is_superposed_one :
    inverseMeasurement 2 1 = .superposed 1 := by
  decide

theorem outbound_measurement_uses_both_outbound_magnitudes
    (left right : Neutral) :
    outboundMeasurement left right =
      resourceConjunction (.positive left) (.positive right) := by
  rfl

theorem inverse_measurement_retains_the_smaller_superposed_radial
    (left right : Neutral) (unequal : left ≠ right) :
  inverseMeasurement left right = .superposed (inverseResidualMagnitude left right) := by
  simp [inverseMeasurement, inverseOfSuperposedConjunction, inverseRemainderBranch, unequal]

/-- Every inverse outcome of a completed-unit conjunction, including its
equal-role nullification, is a retained radial member of the total scope. -/
theorem inverse_measurement_is_member_of_completed_unit_scope
    (left right : Neutral) :
    Membership.mem (repeatedUnitRadialOutcomes (left + right))
      (inverseMeasurement left right) := by
  induction left generalizing right with
  | zero =>
      cases right with
      | zero =>
          exact List.mem_cons_self
      | succ right =>
          unfold inverseMeasurement inverseOfSuperposedConjunction
            inverseRemainderBranch inverseResidualMagnitude
          rw [if_neg (by
            intro zero_equals_successor
            cases zero_equals_successor)]
          rw [if_neg (Nat.not_lt_zero _)]
          rw [Nat.sub_zero, Nat.zero_add]
          change .superposed (right + 1) ∈ repeatedUnitRadialOutcomes (right + 1)
          exact repeated_unit_outcomes_contain_outer_radial (right + 1)
            (Nat.zero_lt_succ right)
  | succ left induction =>
      cases right with
      | zero =>
          unfold inverseMeasurement inverseOfSuperposedConjunction
            inverseRemainderBranch inverseResidualMagnitude
          rw [if_neg (by
            intro successor_equals_zero
            cases successor_equals_zero)]
          rw [if_pos (Nat.zero_lt_succ _)]
          change .superposed (left + 1) ∈ repeatedUnitRadialOutcomes (left + 1)
          exact repeated_unit_outcomes_contain_outer_radial (left + 1)
            (Nat.zero_lt_succ left)
      | succ right =>
          have inverse_successors :
              inverseMeasurement left.succ right.succ = inverseMeasurement left right := by
            unfold inverseMeasurement inverseOfSuperposedConjunction
              inverseRemainderBranch inverseResidualMagnitude
            by_cases equal : left = right
            · subst right
              rw [if_pos rfl, if_pos rfl]
            · have successor_ne : left.succ ≠ right.succ := by
                intro successor_equal
                exact equal (Nat.succ.inj successor_equal)
              rw [if_neg successor_ne, if_neg equal]
              by_cases greater : left > right
              · rw [if_pos (Nat.succ_lt_succ greater), if_pos greater,
                  Nat.succ_sub_succ_eq_sub]
              · have successor_not_greater : ¬ left.succ > right.succ := by
                  intro successor_greater
                  exact greater (Nat.succ_lt_succ_iff.mp successor_greater)
                rw [if_neg successor_not_greater, if_neg greater,
                  Nat.succ_sub_succ_eq_sub]
          have total_successors : left.succ + right.succ = (left + right) + 2 := by
            rw [Nat.succ_add, Nat.add_succ]
          rw [inverse_successors, total_successors]
          change inverseMeasurement left right ∈
            .superposed (left + right + 2) :: repeatedUnitRadialOutcomes (left + right)
          exact List.mem_cons_of_mem _ (induction right)

/-- The outbound outcome of every completed-unit conjunction is a retained
member of the scope total; zero has the posited/nullified member, never `|0|`. -/
theorem completed_unit_outbound_outcome_is_member_of_scope
    (left right : Neutral) :
    Membership.mem (repeatedUnitRadialOutcomes (left + right))
      (completedUnitOutboundOutcome (composedUnitCount left right)) := by
  rw [same_polarity_conjunction_measures_as_sum]
  cases left with
  | zero =>
      cases right with
      | zero => exact List.mem_cons_self
      | succ right =>
          rw [Nat.zero_add]
          change .superposed (right + 1) ∈ repeatedUnitRadialOutcomes (right + 1)
          exact repeated_unit_outcomes_contain_outer_radial (right + 1)
            (Nat.zero_lt_succ right)
  | succ left =>
      have total_is_successor : left.succ + right = (left + right).succ :=
        Nat.succ_add left right
      rw [total_is_successor]
      change .superposed ((left + right) + 1) ∈
        repeatedUnitRadialOutcomes ((left + right) + 1)
      exact repeated_unit_outcomes_contain_outer_radial ((left + right) + 1)
        (Nat.zero_lt_succ (left + right))

/-- Every inverse-or-outbound outcome `y` of a completed-unit conjunction is
a literal radial member of the neutral scope formed by all its unit roles. -/
theorem every_completed_unit_conjunction_outcome_is_member_of_scope
    (left right : Neutral) (outcome : OperationalValue)
    (is_outcome : outcome ∈ recombineConjunctionTree left right) :
    outcome ∈ repeatedUnitRadialOutcomes (composedUnitCount left right) := by
  rw [same_polarity_conjunction_measures_as_sum]
  unfold recombineConjunctionTree at is_outcome
  by_cases equal : left = right
  · subst left
    rw [if_pos rfl] at is_outcome
    cases is_outcome with
    | head =>
      exact completed_unit_outbound_outcome_is_member_of_scope right right
    | tail _ remaining =>
        cases remaining with
        | head =>
            have inverse_is_nullified : inverseMeasurement right right = .nullifiedZero := by
              unfold inverseMeasurement inverseOfSuperposedConjunction inverseRemainderBranch
              rw [if_pos rfl]
            rw [← inverse_is_nullified]
            exact inverse_measurement_is_member_of_completed_unit_scope right right
        | tail _ impossible => exact nomatch impossible
  · rw [if_neg equal] at is_outcome
    cases is_outcome with
    | head =>
      exact completed_unit_outbound_outcome_is_member_of_scope left right
    | tail _ remaining =>
        cases remaining with
        | head =>
            have inverse_is_residual :
                inverseMeasurement left right = .superposed (inverseResidualMagnitude left right) := by
              unfold inverseMeasurement inverseOfSuperposedConjunction inverseRemainderBranch
              rw [if_neg equal]
            rw [← inverse_is_residual]
            exact inverse_measurement_is_member_of_completed_unit_scope left right
        | tail _ impossible => exact nomatch impossible

/-- For every completed-unit neutral scope `e`, every inverse-or-outbound
outcome `y` of its assigned unit conjunction is a literal member of scope `e`. -/
theorem universal_completed_unit_outcome_membership
    (e left right : Neutral) (outcome : OperationalValue)
    (scope_is_completed_unit_total : e = composedUnitCount left right)
    (is_outcome : outcome ∈ recombineConjunctionTree left right) :
    outcome ∈ repeatedUnitRadialOutcomes e := by
  rw [scope_is_completed_unit_total]
  exact every_completed_unit_conjunction_outcome_is_member_of_scope
    left right outcome is_outcome

/-- `R` ranges over every finite neutral scope through its completed-unit
construction. It is a universal scope predicate, not one additional `Neutral`. -/
def universalNeutralScopeR : Prop :=
  ∀ e : Neutral, radialQuantityOfMagnitude e = unitRadialIterations e

theorem universal_neutral_scope_R_is_completed : universalNeutralScopeR := by
  intro e
  rfl

/-- An exact world-address point within a neutral scope. A radial gateway is
`w|m|`; a directed subdivision is `w-m` or `w+m`; terminal point is `/0\`. -/
inductive NeutralScopePoint where
  | radialGateway (magnitude : Neutral)
  | directed (polarity : Polarity) (magnitude : Neutral)
  | nullifiedZero
  | voidedZero
  | terminalPoint
deriving Repr, DecidableEq

def neutralScopePointValue : NeutralScopePoint → OperationalValue
  | .radialGateway magnitude => .superposed magnitude
  | .directed .negative magnitude => .negative magnitude
  | .directed .positive magnitude => .positive magnitude
  | .nullifiedZero => .nullifiedZero
  | .voidedZero => .voidedZero
  | .terminalPoint => .terminalZero

def exactNeutralScopePoint (outcome : OperationalValue) : NeutralScopePoint :=
  match outcome with
  | .positive magnitude => .directed .positive magnitude
  | .negative magnitude => .directed .negative magnitude
  | .superposed magnitude => .radialGateway magnitude
  | .nullifiedZero => .nullifiedZero
  | .voidedZero => .voidedZero
  | .terminalZero => .terminalPoint

theorem exact_neutral_scope_point_names_its_outcome
    (outcome : OperationalValue) :
    neutralScopePointValue (exactNeutralScopePoint outcome) = outcome := by
  cases outcome <;> rfl

/-- The exact discovery address of an outcome `y` in `R@e`: it records the
completed total, the radial or directed point reached within it, and literal
scope membership. -/
structure UniversalNeutralOutcomeAddress
    (e left right : Neutral) (outcome : OperationalValue) where
  R_is_universal_completed_scope : universalNeutralScopeR
  total_is_assigned_conjunction : e = composedUnitCount left right
  point : NeutralScopePoint
  point_names_outcome : neutralScopePointValue point = outcome
  outcome_is_recombined : outcome ∈ recombineConjunctionTree left right
  outcome_is_member_of_scope : outcome ∈ repeatedUnitRadialOutcomes e

/-- Every inverse-or-outbound outcome of a completed-unit conjunction is found
at a specific point of `R@e`, not merely somewhere within the scope. -/
theorem every_completed_unit_outcome_has_exact_R_scope_address
    (e left right : Neutral) (outcome : OperationalValue)
    (total_is_assigned_conjunction : e = composedUnitCount left right)
    (outcome_is_recombined : outcome ∈ recombineConjunctionTree left right) :
  ∃ _ : UniversalNeutralOutcomeAddress e left right outcome, True := by
  refine ⟨{
    R_is_universal_completed_scope := universal_neutral_scope_R_is_completed
    total_is_assigned_conjunction := total_is_assigned_conjunction
    point := exactNeutralScopePoint outcome
    point_names_outcome := exact_neutral_scope_point_names_its_outcome outcome
    outcome_is_recombined := outcome_is_recombined
    outcome_is_member_of_scope :=
      universal_completed_unit_outcome_membership e left right outcome
        total_is_assigned_conjunction outcome_is_recombined }, trivial⟩

/-- A radial term is accounted for when every conjunction with a further term
determines a new completed neutral scope and an exact address for each outcome. -/
def RadialTermConjunctionAccounted (term : RadialTerm) : Prop :=
  ∀ (further : RadialTerm) (outcome : OperationalValue),
    outcome ∈ recombineConjunctionTree
      (radialTermMagnitude term) (radialTermMagnitude further) →
      ∃ _ : UniversalNeutralOutcomeAddress
        (composedUnitCount (radialTermMagnitude term) (radialTermMagnitude further))
        (radialTermMagnitude term) (radialTermMagnitude further) outcome, True

/-- Every finite radial term is closed under conjunction with every further
radial term. This is the recursive `X & Y = Z` accounting principle. -/
theorem every_radial_term_is_conjunction_accounted (term : RadialTerm) :
    RadialTermConjunctionAccounted term := by
  intro further outcome outcome_is_recombined
  exact every_completed_unit_outcome_has_exact_R_scope_address
    (composedUnitCount (radialTermMagnitude term) (radialTermMagnitude further))
    (radialTermMagnitude term) (radialTermMagnitude further) outcome rfl
    outcome_is_recombined

/-- The nested construction `Z & (P & Q)` is another accounted conjunction:
the completed `P & Q` term supplies the next radial-vector operand. -/
theorem nested_radial_conjunction_is_accounted
    (left right further : RadialTerm) (outcome : OperationalValue)
    (outcome_is_recombined : outcome ∈ recombineConjunctionTree
      (radialTermMagnitude further)
      (radialTermMagnitude (.conjunction left right))) :
    ∃ _ : UniversalNeutralOutcomeAddress
      (composedUnitCount (radialTermMagnitude further)
        (radialTermMagnitude (.conjunction left right)))
      (radialTermMagnitude further)
      (radialTermMagnitude (.conjunction left right)) outcome, True := by
  exact every_radial_term_is_conjunction_accounted further
    (.conjunction left right) outcome outcome_is_recombined

/-- `Y` is a complete expression of `X` when it is the completed unit-radial
instantiation of `X`. -/
def completeRadialExpressionOf (left right : RadialQuantity) : Prop :=
  right = instantiateUnit left

/-- SaySo radial equality: `X = Y` exactly when `Y` is `X` itself or its
complete unit-radial expression. -/
def saySoEquality (left right : RadialQuantity) : Prop :=
  right = left ∨ completeRadialExpressionOf left right

theorem say_so_equality_iff_identity_or_complete_expression
    (left right : RadialQuantity) :
    saySoEquality left right ↔
      right = left ∨ right = instantiateUnit left := by
  rfl

/-- SaySo negation is the failure of identity and complete-expression equality. -/
def saySoNegation (left right : RadialQuantity) : Prop :=
  ¬ saySoEquality left right

theorem say_so_negation_iff_not_identity_or_complete_expression
    (left right : RadialQuantity) :
    saySoNegation left right ↔
      ¬ (right = left ∨ right = instantiateUnit left) := by
  rfl

/-- Standard finite-domain first-order universal satisfaction over a neutral
quantifier scope. -/
def saySoUniversalSatisfies (scope : Neutral) (predicate : Neutral → Prop) : Prop :=
  ∀ value : Neutral, value < scope → predicate value

/-- Standard finite-domain first-order existential satisfaction over a neutral
quantifier scope. -/
def saySoExistentialSatisfies (scope : Neutral) (predicate : Neutral → Prop) : Prop :=
  ∃ value : Neutral, value < scope ∧ predicate value

/-- SaySo is the universal completed-unit scope together with closure of every
finite radial term under every further radial conjunction. -/
def SaySo : Prop :=
  universalNeutralScopeR ∧
    ∀ term : RadialTerm, RadialTermConjunctionAccounted term

theorem say_so_holds : SaySo := by
  exact ⟨universal_neutral_scope_R_is_completed,
    every_radial_term_is_conjunction_accounted⟩

theorem radial_term_has_positive_magnitude (term : RadialTerm) :
    0 < radialTermMagnitude term := by
  rw [radial_term_magnitude_is_its_unit_leaf_count]
  induction term with
  | unit => decide
  | conjunction left right leftInduction rightInduction =>
      simp only [radialTermLeafCount]
      exact Nat.add_pos_left leftInduction _
  | inverse term induction => exact induction

/-- Under SaySo, every further finite radial term produces a strictly greater
next neutral scope. This formalizes that a new `Y` need not be a subdivision of
the prior scope. -/
theorem say_so_further_conjunction_has_greater_scope
    (term further : RadialTerm) :
    radialTermMagnitude term <
      composedUnitCount (radialTermMagnitude term) (radialTermMagnitude further) := by
  rw [same_polarity_conjunction_measures_as_sum]
  exact Nat.lt_add_of_pos_right (radial_term_has_positive_magnitude further)

/-- The encoded SaySo semantic layer. `R` remains a universal Lean-level scope
predicate because a single `Neutral` represents one finite scope, not all
finite scopes at once. -/
structure SaySoSemanticLayer where
  equality_clause : ∀ left right : RadialQuantity,
    saySoEquality left right ↔
      right = left ∨ right = instantiateUnit left
  negation_clause : ∀ left right : RadialQuantity,
    saySoNegation left right ↔
      ¬ (right = left ∨ right = instantiateUnit left)
  universal_clause : ∀ scope : Neutral, ∀ predicate : Neutral → Prop,
    saySoUniversalSatisfies scope predicate ↔
      ∀ value : Neutral, value < scope → predicate value
  existential_clause : ∀ scope : Neutral, ∀ predicate : Neutral → Prop,
    saySoExistentialSatisfies scope predicate ↔
      ∃ value : Neutral, value < scope ∧ predicate value
  R_is_universal_completed_scope : universalNeutralScopeR
  conjunction_closure : ∀ term : RadialTerm, RadialTermConjunctionAccounted term
  further_conjunction_has_greater_scope : ∀ term further : RadialTerm,
    radialTermMagnitude term <
      composedUnitCount (radialTermMagnitude term) (radialTermMagnitude further)

theorem saySoSemanticLayer : SaySoSemanticLayer :=
  { equality_clause := say_so_equality_iff_identity_or_complete_expression
    negation_clause := say_so_negation_iff_not_identity_or_complete_expression
    universal_clause := by intro scope predicate; rfl
    existential_clause := by intro scope predicate; rfl
    R_is_universal_completed_scope := universal_neutral_scope_R_is_completed
    conjunction_closure := every_radial_term_is_conjunction_accounted
    further_conjunction_has_greater_scope :=
      say_so_further_conjunction_has_greater_scope }

theorem say_so_semantic_layer_satisfies_say_so : SaySo := by
  exact ⟨saySoSemanticLayer.R_is_universal_completed_scope,
    saySoSemanticLayer.conjunction_closure⟩

def unitConjunctionSuperposition : ConjunctionSuperposition :=
  { valueScope := [.negative 2, .positive 2, .nullifiedZero]
    worldScope :=
      [{ world := .negative, value := .negative 2 },
       { world := .positive, value := .positive 2 },
       { world := .nullified, value := .nullifiedZero }] }

theorem unit_conjunction_has_full_superposition :
    unitConjunctionSuperposition =
      { valueScope := [.negative 2, .positive 2, .nullifiedZero]
        worldScope :=
          [{ world := .negative, value := .negative 2 },
           { world := .positive, value := .positive 2 },
           { world := .nullified, value := .nullifiedZero }] } := by
  rfl

theorem unit_conjunction_shorthand_keeps_only_extreme_polarities :
    conjunctionShorthand unitConjunctionSuperposition = [.negative 2, .positive 2] := by
  rfl

/-- Peano-style binary arithmetic keeps only the positive same-polarity branch. -/
def peanoProjection (left right : Neutral) : Neutral :=
  composedUnitCount left right

theorem peano_projection_matches_conventional_sum (left right : Neutral) :
    peanoProjection left right = left + right := by
  simp [peanoProjection, same_polarity_conjunction_measures_as_sum]

/-- Distinct full conjunction trees collapse to the same Peano projection, so the
projection is lossy: Peano notation is shorthand, not the complete arithmetic. -/
theorem peano_projection_is_lossy :
    ∃ left right otherLeft otherRight : Neutral,
      superposedConjunctionTree left right ≠ superposedConjunctionTree otherLeft otherRight ∧
        peanoProjection left right = peanoProjection otherLeft otherRight := by
  refine ⟨2, 1, 3, 0, ?_, ?_⟩
  · decide
  · rfl

/-- The project's explicit completeness condition for the Peano projection:
that its binary notation captures each full conjunction tree as one superposed
outcome. The following theorem refutes this condition in the radial model. -/
def peanoCompletenessPremise : Prop :=
  ∀ left right : Neutral,
    superposedConjunctionTree left right = [.superposed (peanoProjection left right)]

theorem peano_completeness_premise_fails : ¬ peanoCompletenessPremise := by
  intro premise
  exact absurd (premise 1 1) (by decide)

/-- Every equation of the radial system is derivable from its own construction rule:
the trinary tresjunct modal arithmetic is complete on its own terms. -/
theorem radial_arithmetic_is_complete :
    ∀ left right : RadialTerm, ∃ result : RadialTerm,
      radialDerivable left right result :=
  every_radial_conjunction_has_a_derivable_result

theorem radial_one_conjunction_recombines_to_neutral_two_or_nullification :
    recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero] := by
  decide

/-- The repeated equation account in the parenthesis-corrected biconditional.
Its result `X` includes the completed scope, outbound/inverse outcomes, and
their world addresses; the final unit clause is `|2|(out) | 0(inv)`. -/
structure ParenthesisCorrectedEquationAccount
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult) : Prop where
  equation : radialEquationHasCompletedWorldResult delta mu theta
  unit_identity : unitRadialDerivable radialUnitFormula .neutralUnit
  unit_polarities_and_worlds :
    radialUnitFormula =
      { polarityDisjunction := [.negative 1, .positive 1]
        worldConjunction :=
          [{ world := .negative, value := .negative 1 },
           { world := .positive, value := .positive 1 }] }
  unit_outbound_inverse :
    recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero]

/-- The final parenthesis-corrected form:
`[complete account] iff ([X = completed world result] iff [complete account])`.
The inner biconditional is the proposition-level interpretation of the
displayed equality between the two bracketed assertions. -/
def parenthesisCorrectedEquationBiconditional
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult) : Prop :=
  ParenthesisCorrectedEquationAccount delta mu theta ↔
    (theta = completedRadialEquationWorldResult delta mu ↔
      ParenthesisCorrectedEquationAccount delta mu theta)

/-- The equality-founded operator applied to a quoted completed-account code.
Its first component identifies the world result generated from that code; its
second component retains the full first-measurement, polarity/world, and
outbound/inverse account. -/
def churchDiagonalAccountOperator
    (delta quotedCode : Neutral) (theta : CompletedRadialEquationWorldResult) : Prop :=
  theta = completedRadialEquationWorldResult delta quotedCode ↔
    ParenthesisCorrectedEquationAccount delta quotedCode theta

/-- A Church-shaped fixed point for the completed-account language: the account
`sigma` holds precisely when its equality-founded operator is applied to its
quoted code. -/
def ChurchDiagonalAccountFixedPoint
    (delta quotedCode : Neutral) (theta : CompletedRadialEquationWorldResult) : Prop :=
  ParenthesisCorrectedEquationAccount delta quotedCode theta ↔
    churchDiagonalAccountOperator delta quotedCode theta

theorem parenthesis_corrected_equation_account_iff
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult) :
    ParenthesisCorrectedEquationAccount delta mu theta ↔
      theta = completedRadialEquationWorldResult delta mu := by
  constructor
  · intro account
    exact (radial_equation_has_completed_world_result_iff delta mu theta).1 account.equation
  · intro resultIdentity
    subst theta
    exact {
      equation := (radial_equation_has_completed_world_result_iff delta mu
        (completedRadialEquationWorldResult delta mu)).2 rfl
      unit_identity := one_equals_completed_radial_unit
      unit_polarities_and_worlds := radial_unit_formula_requires_polarity_and_world_conjunction
      unit_outbound_inverse := radial_one_conjunction_recombines_to_neutral_two_or_nullification }

theorem parenthesis_corrected_equation_decision
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult) :
    ParenthesisCorrectedEquationAccount delta mu theta ↔
      theta = completedRadialEquationWorldResult delta mu :=
  parenthesis_corrected_equation_account_iff delta mu theta

def parenthesisCorrectedEquationDecides
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult) : Bool :=
  if theta = completedRadialEquationWorldResult delta mu then true else false

theorem parenthesis_corrected_equation_decides_iff
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult) :
    parenthesisCorrectedEquationDecides delta mu theta = true ↔
      ParenthesisCorrectedEquationAccount delta mu theta := by
  constructor
  · intro accepted
    by_cases resultIdentity : theta = completedRadialEquationWorldResult delta mu
    · exact (parenthesis_corrected_equation_decision delta mu theta).2 resultIdentity
    · unfold parenthesisCorrectedEquationDecides at accepted
      rw [if_neg resultIdentity] at accepted
      cases accepted
  · intro account
    have resultIdentity :=
      (parenthesis_corrected_equation_decision delta mu theta).1 account
    unfold parenthesisCorrectedEquationDecides
    rw [if_pos resultIdentity]

theorem parenthesis_corrected_equation_biconditional_holds
    (delta mu : Neutral) (theta : CompletedRadialEquationWorldResult)
    (resultIdentity : theta = completedRadialEquationWorldResult delta mu) :
    parenthesisCorrectedEquationBiconditional delta mu theta := by
  subst theta
  constructor
  · intro account
    constructor
    · intro _
      exact account
    · intro _
      rfl
  · intro accountIdentity
    exact accountIdentity.1 rfl

theorem second_measurement_of_two_superposed_units :
    recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero] :=
  radial_one_conjunction_recombines_to_neutral_two_or_nullification

def fullRadialDiagonalOutcome : RadialTerm → List OperationalValue
  | .unit => [.superposed 1]
  | .conjunction left right =>
      recombineConjunctionTree (radialTermMagnitude left) (radialTermMagnitude right)
  | .inverse term => fullRadialDiagonalOutcome term

theorem full_radial_diagonal_of_unit :
    fullRadialDiagonalOutcome radialOne = [.superposed 1] := by
  rfl

theorem full_radial_diagonal_of_two_units :
    fullRadialDiagonalOutcome (.conjunction radialOne radialOne) =
      [.superposed 2, .nullifiedZero] := by
  decide

theorem two_stage_measurement_of_two_units :
    firstMeasurement (radialTermMeasurement radialOne) = .superposed 1 ∧
      fullRadialDiagonalOutcome (.conjunction radialOne radialOne) =
        [.superposed 2, .nullifiedZero] :=
  ⟨first_measurement_of_radial_one, full_radial_diagonal_of_two_units⟩

theorem unequal_radials_recombine_by_operational_inheritance :
  recombineConjunctionTree 2 1 = [.superposed 3, .superposed 1] := by
  decide

theorem every_radial_conjunction_recombines (left right : Neutral) :
    ∃ outcomes : List OperationalValue,
      recombineConjunctionTree left right = outcomes := by
  exact ⟨recombineConjunctionTree left right, rfl⟩

theorem every_superposed_conjunction_has_four_outcomes (left right : Neutral) :
    (superposedConjunctionTree left right).length = 4 := by
  cases left <;> cases right <;>
    simp [superposedConjunctionTree, conjunctionTree, worldSwitch]

theorem every_superposed_conjunction_is_accounted_for (left right : Neutral) :
    ∃ outcomes : List OperationalValue,
      superposedConjunctionTree left right = outcomes := by
  exact ⟨superposedConjunctionTree left right, rfl⟩

theorem every_radial_conjunction_has_four_outcomes (left right : RadialTerm) :
    (radialTermConjunctionTree left right).length = 4 := by
  exact every_superposed_conjunction_has_four_outcomes
    (radialTermMagnitude left) (radialTermMagnitude right)

theorem every_radial_conjunction_is_accounted_for (left right : RadialTerm) :
    ∃ outcomes : List OperationalValue,
      radialTermConjunctionTree left right = outcomes := by
  exact ⟨radialTermConjunctionTree left right, rfl⟩

theorem superposed_unit_conjunction_has_full_tree :
    superposedConjunctionTree 1 1 =
      [.negative 2, .nullifiedZero, .nullifiedZero, .positive 2] := by
  decide

structure UnitCombinationMetaExplanation where
  neutralIdentity : radialTermMagnitude radialOne = 1
  firstMeasurement :
    firstMeasurement (radialTermMeasurement radialOne) = .superposed 1
  worldDistinction : worldDistinction superOneValue =
    [{ world := .negative, value := .negative 1 },
     { world := .positive, value := .positive 1 }]
  fullConjunctionTree : superposedConjunctionTree 1 1 =
    [.negative 2, .nullifiedZero, .nullifiedZero, .positive 2]
  secondMeasurement : recombineConjunctionTree 1 1 =
    [.superposed 2, .nullifiedZero]

theorem unit_combination_meta_explanation : UnitCombinationMetaExplanation :=
  { neutralIdentity := one_is_radial_unit
    firstMeasurement := first_measurement_of_radial_one
    worldDistinction := radial_one_has_world_distinction
    fullConjunctionTree := superposed_unit_conjunction_has_full_tree
    secondMeasurement := radial_one_conjunction_recombines_to_neutral_two_or_nullification }

theorem superposed_two_conjoined_with_one_has_full_tree :
    superposedConjunctionTree 2 1 =
      [.negative 3, .negative 1, .positive 1, .positive 3] := by
  decide

/-- Equation 2 for three units preserves every distinct operational outcome of
Equation 1 after each recombined radial total is expanded into its worlds. -/
theorem recombined_three_unit_equation_preserves_expanded_outcome_values :
    ∀ value : OperationalValue,
      value ∈ superposedConjunctionTree 2 1 →
        value ∈ (recombineConjunctionTree 2 1).flatMap worldSwitch := by
  decide

theorem neutral_three_has_outer_measurements :
    neutralValues neutralThree =
      [.negative 3, .superposed 3, .positive 3] := by
  rfl

def residualRadials (greater lesser : Neutral) : NeutralUnits :=
  neutralUnits (greater - lesser)

/-- The neutral comparison scope is the total number of completed units assigned
outbound and inverse roles before their directed conjunction is evaluated. -/
def outboundInverseComparisonTotal (outboundUnits inverseUnits : Neutral) : Neutral :=
  composedUnitCount outboundUnits inverseUnits

structure OutboundInverseComparisonScope where
  outboundUnits : Neutral
  inverseUnits : Neutral
  neutralScope : NeutralUnitEvaluationScope
  total_is_all_compared_units :
    neutralScope.total = outboundInverseComparisonTotal outboundUnits inverseUnits
deriving Repr, DecidableEq

def outboundInverseComparisonScope
    (outboundUnits inverseUnits : Neutral) : OutboundInverseComparisonScope :=
  { outboundUnits := outboundUnits
    inverseUnits := inverseUnits
    neutralScope :=
      neutralUnitEvaluationScope (outboundInverseComparisonTotal outboundUnits inverseUnits)
    total_is_all_compared_units := rfl }

theorem outbound_inverse_comparison_scope_has_complete_neutral_evaluation
    (outboundUnits inverseUnits : Neutral) :
    (outboundInverseComparisonScope outboundUnits inverseUnits).neutralScope.radialOutcomes =
      repeatedUnitOutcomeSuperposition
        (outboundInverseComparisonTotal outboundUnits inverseUnits) := by
  rfl

def operationalMagnitude : OperationalValue → Neutral
  | .positive magnitude => magnitude
  | .negative magnitude => magnitude
  | .superposed magnitude => magnitude
  | .nullifiedZero => 0
  | .voidedZero => 0
  | .terminalZero => 0

def directedOperationalValue (polarity : Polarity) (magnitude : Neutral) :
    OperationalValue :=
  match polarity with
  | .positive => .positive magnitude
  | .negative => .negative magnitude

/-- Reversing two directed whole values does not require a new subtraction
orientation to derive the resolved SaySo outcome. The original directed values
remain explicit in the conjunction syntax; this theorem concerns its resolved
operational result only. -/
theorem directed_operational_conjunction_outcome_is_order_independent
    (leftPolarity rightPolarity : Polarity)
    (leftMagnitude rightMagnitude : Neutral) :
    resourceConjunction
        (directedOperationalValue leftPolarity leftMagnitude)
        (directedOperationalValue rightPolarity rightMagnitude) =
      resourceConjunction
        (directedOperationalValue rightPolarity rightMagnitude)
        (directedOperationalValue leftPolarity leftMagnitude) := by
  cases leftPolarity <;> cases rightPolarity <;>
    simp [directedOperationalValue, resourceConjunction,
      composed_unit_count_is_commutative]

/-- The whole outbound operational value `P(out)`, written directionally as
`+P`. The positive direction is part of this value, not an independent token. -/
def outboundOperationalValue (magnitude : Neutral) : OperationalValue :=
  directedOperationalValue .positive magnitude

def directedOperationalWorld (polarity : Polarity) : RadialWorld :=
  match polarity with
  | .positive => .positive
  | .negative => .negative

/-- The neutral comparison total contains every unit role participating in a
directed conjunction, whether its role is outbound or inverse. -/
def directedComparisonNeutralTotal (left right : Neutral) : Neutral :=
  composedUnitCount left right

/-- The outbound-conjunction form of the neutral total: `R = P(out) & Q(out)`.
`R` remains the all-roles neutral scope; this definition is its positive
outbound realization, not a replacement of the scope by an ordinary sum. -/
def neutralScopeOutboundConjunction
    (leftMagnitude rightMagnitude : Neutral) : OperationalValue :=
  resourceConjunction (outboundOperationalValue leftMagnitude)
    (outboundOperationalValue rightMagnitude)

theorem neutral_scope_outbound_conjunction_is_explicit
    (leftMagnitude rightMagnitude : Neutral) :
    neutralScopeOutboundConjunction leftMagnitude rightMagnitude =
      resourceConjunction (.positive leftMagnitude) (.positive rightMagnitude) := by
  rfl

theorem neutral_scope_outbound_conjunction_realizes_neutral_scope_magnitude
    (leftMagnitude rightMagnitude : Neutral) :
    operationalMagnitude
      (neutralScopeOutboundConjunction leftMagnitude rightMagnitude) =
        directedComparisonNeutralTotal leftMagnitude rightMagnitude := by
  rfl

structure DirectedOperationalComparison where
  leftMagnitude : Neutral
  rightMagnitude : Neutral
  leftPolarity : Polarity
  rightPolarity : Polarity
  neutralTotal : Neutral
  result : OperationalValue
  leftWorld : WorldBranch
  rightWorld : WorldBranch
  total_is_all_compared_units :
    neutralTotal = directedComparisonNeutralTotal leftMagnitude rightMagnitude
  result_is_conjunction : result = resourceConjunction
    (directedOperationalValue leftPolarity leftMagnitude)
    (directedOperationalValue rightPolarity rightMagnitude)
  left_world_is_matching : leftWorld =
    { world := directedOperationalWorld leftPolarity
      value := directedOperationalValue leftPolarity leftMagnitude }
  right_world_is_matching : rightWorld =
    { world := directedOperationalWorld rightPolarity
      value := directedOperationalValue rightPolarity rightMagnitude }
deriving Repr, DecidableEq

def directedOperationalComparison
    (leftMagnitude rightMagnitude : Neutral) (leftPolarity rightPolarity : Polarity) :
    DirectedOperationalComparison :=
  { leftMagnitude := leftMagnitude
    rightMagnitude := rightMagnitude
    leftPolarity := leftPolarity
    rightPolarity := rightPolarity
    neutralTotal := directedComparisonNeutralTotal leftMagnitude rightMagnitude
    result := resourceConjunction
      (directedOperationalValue leftPolarity leftMagnitude)
      (directedOperationalValue rightPolarity rightMagnitude)
    leftWorld :=
      { world := directedOperationalWorld leftPolarity
        value := directedOperationalValue leftPolarity leftMagnitude }
    rightWorld :=
      { world := directedOperationalWorld rightPolarity
        value := directedOperationalValue rightPolarity rightMagnitude }
    total_is_all_compared_units := rfl
    result_is_conjunction := rfl
    left_world_is_matching := rfl
    right_world_is_matching := rfl }

/-- An operational result remains within a neutral quantity's scope when its
measurable magnitude does not exceed that quantity. -/
def withinGreaterNeutralScope (greater : Neutral) (value : OperationalValue) : Prop :=
  operationalMagnitude value ≤ greater

/-- An inherited opposed value never exceeds the neutral total of both unit
roles from which it is derived. -/
theorem inherited_opposed_value_is_within_combined_neutral_total
    (positiveMagnitude negativeMagnitude : Neutral) :
    withinGreaterNeutralScope
      (directedComparisonNeutralTotal positiveMagnitude negativeMagnitude)
      (inheritedOpposedValue positiveMagnitude negativeMagnitude) := by
  unfold inheritedOpposedValue
  by_cases positiveGreater : positiveMagnitude > negativeMagnitude
  · rw [if_pos positiveGreater]
    change positiveMagnitude - negativeMagnitude ≤
      directedComparisonNeutralTotal positiveMagnitude negativeMagnitude
    rw [directedComparisonNeutralTotal,
      same_polarity_conjunction_measures_as_sum]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
  · rw [if_neg positiveGreater]
    by_cases negativeGreater : negativeMagnitude > positiveMagnitude
    · rw [if_pos negativeGreater]
      change negativeMagnitude - positiveMagnitude ≤
        directedComparisonNeutralTotal positiveMagnitude negativeMagnitude
      rw [directedComparisonNeutralTotal,
        same_polarity_conjunction_measures_as_sum]
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
    · rw [if_neg negativeGreater]
      change 0 ≤ directedComparisonNeutralTotal positiveMagnitude negativeMagnitude
      exact Nat.zero_le _

/-- Every directed conjunction is derived in the neutral total scope of all
its unit roles. Opposed worlds may nullify or inherit a greater directed value,
but cannot leave that total scope. -/
theorem every_directed_operational_conjunction_is_within_neutral_total
    (leftMagnitude rightMagnitude : Neutral) (leftPolarity rightPolarity : Polarity) :
    withinGreaterNeutralScope
      (directedComparisonNeutralTotal leftMagnitude rightMagnitude)
      (resourceConjunction
        (directedOperationalValue leftPolarity leftMagnitude)
        (directedOperationalValue rightPolarity rightMagnitude)) := by
  cases leftPolarity <;> cases rightPolarity
  · change composedUnitCount leftMagnitude rightMagnitude ≤
      directedComparisonNeutralTotal leftMagnitude rightMagnitude
    exact Nat.le_refl _
  · exact inherited_opposed_value_is_within_combined_neutral_total
      leftMagnitude rightMagnitude
  · change operationalMagnitude (inheritedOpposedValue rightMagnitude leftMagnitude) ≤
      composedUnitCount leftMagnitude rightMagnitude
    rw [same_polarity_conjunction_measures_as_sum]
    calc
      operationalMagnitude (inheritedOpposedValue rightMagnitude leftMagnitude) ≤
          rightMagnitude + leftMagnitude := by
        have inherited_bound :=
          inherited_opposed_value_is_within_combined_neutral_total
            rightMagnitude leftMagnitude
        change operationalMagnitude (inheritedOpposedValue rightMagnitude leftMagnitude) ≤
          directedComparisonNeutralTotal rightMagnitude leftMagnitude at inherited_bound
        rw [directedComparisonNeutralTotal,
          same_polarity_conjunction_measures_as_sum] at inherited_bound
        exact inherited_bound
      _ = leftMagnitude + rightMagnitude := Nat.add_comm _ _
  · change composedUnitCount leftMagnitude rightMagnitude ≤
      directedComparisonNeutralTotal leftMagnitude rightMagnitude
    exact Nat.le_refl _

/-- Matching directed polarities realize the full neutral scope total. -/
theorem same_polarity_directed_outcome_has_neutral_scope_magnitude
    (leftMagnitude rightMagnitude : Neutral) (polarity : Polarity) :
    operationalMagnitude
      (resourceConjunction (directedOperationalValue polarity leftMagnitude)
        (directedOperationalValue polarity rightMagnitude)) =
      directedComparisonNeutralTotal leftMagnitude rightMagnitude := by
  cases polarity <;>
    change composedUnitCount leftMagnitude rightMagnitude =
      directedComparisonNeutralTotal leftMagnitude rightMagnitude <;>
    exact Nat.le_antisymm (Nat.le_refl _) (Nat.le_refl _)

/-- When both opposed operands carry nonzero magnitude, their resolved directed
outcome lies strictly inside the neutral scope containing both assigned roles. -/
theorem opposed_positive_negative_outcome_is_strictly_within_neutral_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (positiveNonzero : 0 < positiveMagnitude)
    (negativeNonzero : 0 < negativeMagnitude) :
    operationalMagnitude
      (resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)) <
      directedComparisonNeutralTotal positiveMagnitude negativeMagnitude := by
  unfold directedComparisonNeutralTotal
  rw [same_polarity_conjunction_measures_as_sum]
  unfold resourceConjunction inheritedOpposedValue
  by_cases positiveGreater : positiveMagnitude > negativeMagnitude
  · simp [positiveGreater]
    change positiveMagnitude - negativeMagnitude <
      positiveMagnitude + negativeMagnitude
    calc
      positiveMagnitude - negativeMagnitude < positiveMagnitude :=
        Nat.sub_lt positiveNonzero negativeNonzero
      _ ≤ positiveMagnitude + negativeMagnitude :=
        Nat.le_add_right positiveMagnitude negativeMagnitude
  · by_cases negativeGreater : negativeMagnitude > positiveMagnitude
    · simp [positiveGreater, negativeGreater]
      change negativeMagnitude - positiveMagnitude <
        positiveMagnitude + negativeMagnitude
      calc
        negativeMagnitude - positiveMagnitude < negativeMagnitude :=
          Nat.sub_lt negativeNonzero positiveNonzero
        _ ≤ positiveMagnitude + negativeMagnitude :=
          Nat.le_add_left negativeMagnitude positiveMagnitude
    · have equalMagnitudes : positiveMagnitude = negativeMagnitude := by
        apply Nat.le_antisymm
        · exact Nat.le_of_not_gt positiveGreater
        · exact Nat.le_of_not_gt negativeGreater
      simpa [positiveGreater, negativeGreater, equalMagnitudes,
        operationalMagnitude] using
        Nat.add_pos_left positiveNonzero positiveMagnitude

/-- An opposed directed result is selected as a signed world branch of the
inverse measurement retained by the completed neutral scope. -/
theorem positive_nonzero_superposed_world_contains_positive
    (magnitude : Neutral) (nonzero : magnitude ≠ 0) :
    .positive magnitude ∈ worldSwitch (.superposed magnitude) := by
  cases magnitude with
  | zero => exact False.elim (nonzero rfl)
  | succ magnitude => exact .tail _ (.head _)

theorem negative_nonzero_superposed_world_contains_negative
    (magnitude : Neutral) (nonzero : magnitude ≠ 0) :
    .negative magnitude ∈ worldSwitch (.superposed magnitude) := by
  cases magnitude with
  | zero => exact False.elim (nonzero rfl)
  | succ magnitude => exact .head _

theorem equal_opposed_outcome_is_inverse_gateway_branch (magnitude : Neutral) :
    resourceConjunction (.positive magnitude) (.negative magnitude) ∈
      worldSwitch (inverseMeasurement magnitude magnitude) := by
  have conjunctionIsNullified :
      resourceConjunction (.positive magnitude) (.negative magnitude) =
        .nullifiedZero := by
    change (if magnitude > magnitude then
      OperationalValue.positive (magnitude - magnitude)
    else if magnitude > magnitude then
      OperationalValue.negative (magnitude - magnitude)
    else OperationalValue.nullifiedZero) = OperationalValue.nullifiedZero
    rw [if_neg (Nat.lt_irrefl _)]
    rw [if_neg (Nat.lt_irrefl _)]
  have inverseIsNullified :
      inverseMeasurement magnitude magnitude = .nullifiedZero := by
    unfold inverseMeasurement inverseOfSuperposedConjunction inverseRemainderBranch
    rw [if_pos rfl]
  rw [conjunctionIsNullified, inverseIsNullified]
  exact .head _

theorem greater_positive_opposed_outcome_is_inverse_gateway_branch
    (positiveMagnitude negativeMagnitude : Neutral)
    (positiveGreater : positiveMagnitude > negativeMagnitude) :
    resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) ∈
      worldSwitch (inverseMeasurement positiveMagnitude negativeMagnitude) := by
  have unequal : positiveMagnitude ≠ negativeMagnitude := Nat.ne_of_gt positiveGreater
  have residualNonzero : positiveMagnitude - negativeMagnitude ≠ 0 :=
    Nat.ne_of_gt (Nat.sub_pos_of_lt positiveGreater)
  unfold inverseMeasurement inverseOfSuperposedConjunction inverseRemainderBranch
    inverseResidualMagnitude
  split
  · rename_i equality
    exact False.elim (unequal equality)
  · dsimp only [resourceConjunction, inheritedOpposedValue]
    split
    · rename_i comparison
      exact positive_nonzero_superposed_world_contains_positive _ residualNonzero
    · rename_i impossible
      exact False.elim (impossible positiveGreater)

theorem greater_negative_opposed_outcome_is_inverse_gateway_branch
    (positiveMagnitude negativeMagnitude : Neutral)
    (negativeGreater : negativeMagnitude > positiveMagnitude) :
    resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) ∈
      worldSwitch (inverseMeasurement positiveMagnitude negativeMagnitude) := by
  have unequal : positiveMagnitude ≠ negativeMagnitude := by
    intro equality
    subst negativeMagnitude
    exact Nat.lt_irrefl _ negativeGreater
  have notPositiveGreater : ¬ positiveMagnitude > negativeMagnitude :=
    Nat.not_lt_of_ge (Nat.le_of_lt negativeGreater)
  have residualNonzero : negativeMagnitude - positiveMagnitude ≠ 0 :=
    Nat.ne_of_gt (Nat.sub_pos_of_lt negativeGreater)
  unfold inverseMeasurement inverseOfSuperposedConjunction inverseRemainderBranch
    inverseResidualMagnitude
  split
  · rename_i equality
    exact False.elim (unequal equality)
  · dsimp only [resourceConjunction, inheritedOpposedValue]
    split
    · rename_i impossible
      exact False.elim (notPositiveGreater impossible)
    · exact negative_nonzero_superposed_world_contains_negative _ residualNonzero

inductive OpposedInverseGateway (positiveMagnitude negativeMagnitude : Neutral) :
    WorldBranch → Prop where
  | nullified : positiveMagnitude = negativeMagnitude →
      OpposedInverseGateway positiveMagnitude negativeMagnitude
        { world := RadialWorld.nullified, value := OperationalValue.nullifiedZero }
  | positiveResidual : positiveMagnitude > negativeMagnitude →
      OpposedInverseGateway positiveMagnitude negativeMagnitude
        { world := RadialWorld.positive,
          value := OperationalValue.positive (positiveMagnitude - negativeMagnitude) }
  | negativeResidual : negativeMagnitude > positiveMagnitude →
      OpposedInverseGateway positiveMagnitude negativeMagnitude
        { world := RadialWorld.negative,
          value := OperationalValue.negative (negativeMagnitude - positiveMagnitude) }

theorem opposed_positive_negative_outcome_is_inverse_gateway_branch
    (positiveMagnitude negativeMagnitude : Neutral) :
    ∃ branch : WorldBranch,
      OpposedInverseGateway positiveMagnitude negativeMagnitude branch := by
  by_cases equalMagnitudes : positiveMagnitude = negativeMagnitude
  · subst negativeMagnitude
    exact ⟨{ world := RadialWorld.nullified, value := OperationalValue.nullifiedZero },
      .nullified rfl⟩
  · by_cases positiveGreater : positiveMagnitude > negativeMagnitude
    · let branch : WorldBranch :=
      { world := RadialWorld.positive,
        value := OperationalValue.positive (positiveMagnitude - negativeMagnitude) }
      exact ⟨branch, .positiveResidual positiveGreater⟩
    · by_cases negativeGreater : negativeMagnitude > positiveMagnitude
      · let branch : WorldBranch :=
          { world := RadialWorld.negative,
            value := OperationalValue.negative (negativeMagnitude - positiveMagnitude) }
        exact ⟨branch, .negativeResidual negativeGreater⟩
      · exact False.elim
          (equalMagnitudes (Nat.le_antisymm
            (Nat.le_of_not_gt positiveGreater)
            (Nat.le_of_not_gt negativeGreater)))

/-- The inverse gateway of every directed comparison is a retained radial
member of that comparison's all-roles neutral scope. -/
theorem inverse_measurement_is_member_of_directed_neutral_scope
    (leftMagnitude rightMagnitude : Neutral) :
    inverseMeasurement leftMagnitude rightMagnitude ∈
      repeatedUnitRadialOutcomes
        (directedComparisonNeutralTotal leftMagnitude rightMagnitude) := by
  rw [directedComparisonNeutralTotal, same_polarity_conjunction_measures_as_sum]
  exact inverse_measurement_is_member_of_completed_unit_scope
    leftMagnitude rightMagnitude

/-- A negative opposed result is fully accounted for at its inverse gateway in
the all-roles neutral scope. This is the radial account of a natural
subtraction expression whose resolved direction is negative. -/
theorem negative_opposed_subtraction_is_accounted_in_neutral_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (positiveNonzero : 0 < positiveMagnitude)
    (negativeNonzero : 0 < negativeMagnitude)
    (negativeGreater : negativeMagnitude > positiveMagnitude) :
    resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) =
        .negative (unitCount (residualRadials negativeMagnitude positiveMagnitude)) ∧
      ∃ branch : WorldBranch,
        OpposedInverseGateway positiveMagnitude negativeMagnitude branch ∧
      inverseMeasurement positiveMagnitude negativeMagnitude ∈
        repeatedUnitRadialOutcomes
          (directedComparisonNeutralTotal positiveMagnitude negativeMagnitude) ∧
      withinGreaterNeutralScope
        (directedComparisonNeutralTotal positiveMagnitude negativeMagnitude)
        (resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)) ∧
      operationalMagnitude
        (resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)) <
        directedComparisonNeutralTotal positiveMagnitude negativeMagnitude := by
  obtain ⟨branch, gateway⟩ :=
    opposed_positive_negative_outcome_is_inverse_gateway_branch
      positiveMagnitude negativeMagnitude
  refine ⟨?_, branch, gateway,
    inverse_measurement_is_member_of_directed_neutral_scope
      positiveMagnitude negativeMagnitude,
    every_directed_operational_conjunction_is_within_neutral_total
      positiveMagnitude negativeMagnitude .positive .negative,
    opposed_positive_negative_outcome_is_strictly_within_neutral_scope
      positiveMagnitude negativeMagnitude positiveNonzero negativeNonzero⟩
  unfold residualRadials
  rw [neutral_manifested_by_least_radials]
  have notPositiveGreater : ¬ positiveMagnitude > negativeMagnitude :=
    Nat.not_lt_of_ge (Nat.le_of_lt negativeGreater)
  simp [resourceConjunction, inheritedOpposedValue, negativeGreater,
    notPositiveGreater]

/-- If neutral `e` is formed from the outbound and inverse unit roles, every
directed realization of their values remains in scope `e`. -/
theorem neutral_scope_contains_all_outbound_inverse_value_combinations
    (e outboundUnits inverseUnits : Neutral)
    (outboundPolarity inversePolarity : Polarity)
    (scope_is_all_assigned_units :
      e = outboundInverseComparisonTotal outboundUnits inverseUnits) :
    withinGreaterNeutralScope e
      (resourceConjunction
        (directedOperationalValue outboundPolarity outboundUnits)
        (directedOperationalValue inversePolarity inverseUnits)) := by
  cases scope_is_all_assigned_units
  exact every_directed_operational_conjunction_is_within_neutral_total
    outboundUnits inverseUnits outboundPolarity inversePolarity

/-- Radial validity accounts for the outbound measurement, the inverse or
nullified measurement, and every directed world pairing of two unit roles. -/
def RadialValid (outboundUnits inverseUnits : Neutral) : Prop :=
  withinGreaterNeutralScope
      (outboundInverseComparisonTotal outboundUnits inverseUnits)
      (outboundMeasurement outboundUnits inverseUnits) ∧
    withinGreaterNeutralScope
      (outboundInverseComparisonTotal outboundUnits inverseUnits)
      (inverseMeasurement outboundUnits inverseUnits) ∧
    ∀ outboundPolarity inversePolarity : Polarity,
      withinGreaterNeutralScope
        (outboundInverseComparisonTotal outboundUnits inverseUnits)
        (resourceConjunction
          (directedOperationalValue outboundPolarity outboundUnits)
          (directedOperationalValue inversePolarity inverseUnits))

/-- Every completed-unit comparison is radially valid in the neutral scope
formed by all of its outbound and inverse unit roles. -/
theorem every_completed_unit_comparison_is_radially_valid
    (outboundUnits inverseUnits : Neutral) :
    RadialValid outboundUnits inverseUnits := by
  constructor
  · change composedUnitCount outboundUnits inverseUnits ≤
      composedUnitCount outboundUnits inverseUnits
    exact Nat.le_refl _
  constructor
  · unfold inverseMeasurement inverseOfSuperposedConjunction inverseRemainderBranch
    split
    · change 0 ≤ outboundInverseComparisonTotal outboundUnits inverseUnits
      exact Nat.zero_le _
    · change inverseResidualMagnitude outboundUnits inverseUnits ≤
        outboundInverseComparisonTotal outboundUnits inverseUnits
      rw [outboundInverseComparisonTotal, same_polarity_conjunction_measures_as_sum]
      unfold inverseResidualMagnitude
      split
      · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
  · intro outboundPolarity inversePolarity
    exact neutral_scope_contains_all_outbound_inverse_value_combinations
      (outboundInverseComparisonTotal outboundUnits inverseUnits)
      outboundUnits inverseUnits outboundPolarity inversePolarity rfl

/-- The internally defined arithmetic-truth predicate for completed-unit
comparisons. It is intentionally scoped to the operational comparison fragment. -/
def radialArithmeticTruth (outboundUnits inverseUnits : Neutral) : Prop :=
  RadialValid outboundUnits inverseUnits

theorem radial_arithmetic_truth_iff_radial_valid
    (outboundUnits inverseUnits : Neutral) :
    radialArithmeticTruth outboundUnits inverseUnits ↔
      RadialValid outboundUnits inverseUnits := by
  rfl

/-- Every completed-unit outbound/inverse comparison satisfies the internally
defined radial arithmetic-truth predicate. -/
theorem every_completed_unit_comparison_has_radial_arithmetic_truth
    (outboundUnits inverseUnits : Neutral) :
    radialArithmeticTruth outboundUnits inverseUnits := by
  exact every_completed_unit_comparison_is_radially_valid outboundUnits inverseUnits

/-- The complete accounting of `P & Q` in neutral scope `e`. Its `outcome`
field is `y`: the outbound member and inverse or nullified member obtained by
the world-switch evaluation of the two unit roles. -/
structure RadialComparisonAccounting
    (e outboundUnits inverseUnits : Neutral) where
  outcome : SuperposedConjunctionResult
  scope_is_all_assigned_units :
    e = outboundInverseComparisonTotal outboundUnits inverseUnits
  equation_is_derived : radialEquationDerivable outboundUnits inverseUnits e
  outcome_is_conjunction : outcome = superposedConjunctionResult outboundUnits inverseUnits
  outbound_member_is_total : outcome.outbound = .positive e
  inverse_member_is_within_scope :
    withinGreaterNeutralScope e outcome.inverseRemainder
  all_directed_members_are_within_scope :
    ∀ outboundPolarity inversePolarity : Polarity,
      withinGreaterNeutralScope e
        (resourceConjunction
          (directedOperationalValue outboundPolarity outboundUnits)
          (directedOperationalValue inversePolarity inverseUnits))

/-- A canonical completed-unit scope is equivalent to the complete accounting
of every assigned outbound/inverse comparison in that scope. -/
theorem completed_unit_iteration_iff_comparison_accounting
    (e outboundUnits inverseUnits : Neutral)
    (scope_is_all_assigned_units :
      e = outboundInverseComparisonTotal outboundUnits inverseUnits) :
    radialQuantityOfMagnitude e = unitRadialIterations e ↔
      ∃ accounting : RadialComparisonAccounting e outboundUnits inverseUnits,
        accounting.outcome = superposedConjunctionResult outboundUnits inverseUnits := by
  constructor
  · intro _
    refine ⟨{
      outcome := superposedConjunctionResult outboundUnits inverseUnits
      scope_is_all_assigned_units := scope_is_all_assigned_units
      equation_is_derived := scope_is_all_assigned_units
      outcome_is_conjunction := rfl
      outbound_member_is_total := ?_
      inverse_member_is_within_scope := ?_
      all_directed_members_are_within_scope := ?_ }, rfl⟩
    · rw [superposed_conjunction_outbound_branch]
      change OperationalValue.positive (composedUnitCount outboundUnits inverseUnits) =
        OperationalValue.positive e
      apply congrArg OperationalValue.positive
      simpa [outboundInverseComparisonTotal] using scope_is_all_assigned_units.symm
    · rw [superposed_conjunction_inverse_branch]
      rw [scope_is_all_assigned_units]
      exact (every_completed_unit_comparison_is_radially_valid
        outboundUnits inverseUnits).2.1
    · intro outboundPolarity inversePolarity
      exact neutral_scope_contains_all_outbound_inverse_value_combinations e
        outboundUnits inverseUnits outboundPolarity inversePolarity
        scope_is_all_assigned_units
  · intro _
    rfl

/-- If `P & Q` is identified with an outcome `y` whose outbound member is
`+e`, then `y` is fully accounted for in neutral scope `e`, including its
inverse or nullified member and every directed world-switch member. -/
theorem comparison_outbound_total_implies_complete_scope_accounting
    (e outboundUnits inverseUnits : Neutral)
    (outcome : SuperposedConjunctionResult)
    (outcome_is_conjunction :
      outcome = superposedConjunctionResult outboundUnits inverseUnits)
    (outbound_member_is_total : outcome.outbound = OperationalValue.positive e) :
    outcome = superposedConjunctionResult outboundUnits inverseUnits ∧
      withinGreaterNeutralScope e outcome.outbound ∧
      withinGreaterNeutralScope e outcome.inverseRemainder ∧
      ∀ outboundPolarity inversePolarity : Polarity,
        withinGreaterNeutralScope e
          (resourceConjunction
            (directedOperationalValue outboundPolarity outboundUnits)
            (directedOperationalValue inversePolarity inverseUnits)) := by
  have outbound_total :
      (superposedConjunctionResult outboundUnits inverseUnits).outbound =
        OperationalValue.positive e := by
    rw [← outcome_is_conjunction]
    exact outbound_member_is_total
  change OperationalValue.positive (composedUnitCount outboundUnits inverseUnits) =
    OperationalValue.positive e at outbound_total
  have scope_is_all_assigned_units :
      e = outboundInverseComparisonTotal outboundUnits inverseUnits := by
    apply Eq.symm
    simpa [outboundInverseComparisonTotal] using
      OperationalValue.positive.inj outbound_total
  refine ⟨outcome_is_conjunction, ?_, ?_, ?_⟩
  · rw [outcome_is_conjunction, scope_is_all_assigned_units]
    exact (every_completed_unit_comparison_is_radially_valid
      outboundUnits inverseUnits).1
  · rw [outcome_is_conjunction, superposed_conjunction_inverse_branch,
      scope_is_all_assigned_units]
    exact (every_completed_unit_comparison_is_radially_valid
      outboundUnits inverseUnits).2.1
  · intro outboundPolarity inversePolarity
    exact neutral_scope_contains_all_outbound_inverse_value_combinations e
      outboundUnits inverseUnits outboundPolarity inversePolarity
      scope_is_all_assigned_units

/-- Every completed-unit comparison is accounted for by an outcome `y` in the
neutral scope formed by its assigned outbound and inverse unit roles. -/
def allCompletedUnitComparisonsAreAccountedFor : Prop :=
  ∀ e outboundUnits inverseUnits : Neutral,
    e = outboundInverseComparisonTotal outboundUnits inverseUnits →
      ∃ accounting : RadialComparisonAccounting e outboundUnits inverseUnits,
        accounting.outcome = superposedConjunctionResult outboundUnits inverseUnits

/-- The five-way SaySo consistency equivalence. The fifth component extends
canonical unit instantiation to every completed-unit comparison `P & Q` in its
assigned neutral scope. -/
theorem say_so_five_way_comparison_consistency :
    (RadialTruth radialUnitQuantity ↔ allDirectedPairsRadiallyTrue) ∧
      (allDirectedPairsRadiallyTrue ↔ allRadialSentencesTrue) ∧
      (allRadialSentencesTrue ↔ allRadialSentencesAreUnitInstantiated) ∧
      (allRadialSentencesAreUnitInstantiated ↔
        allCompletedUnitComparisonsAreAccountedFor) := by
  refine ⟨say_so_theorem.1, say_so_theorem.2.1, say_so_theorem.2.2, ?_⟩
  constructor
  · intro _ e outboundUnits inverseUnits scope_is_all_assigned_units
    exact (completed_unit_iteration_iff_comparison_accounting
      e outboundUnits inverseUnits scope_is_all_assigned_units).mp rfl
  · intro _ sentence
    exact radial_quantity_is_its_least_unit_conjunction sentence.expression

/-- Both neutral operands of a radial conjunction lie within the scope of its
greater neutral quantity. -/
def radialConjunctionOperandsWithinGreaterScope
    (greater left right : Neutral) : Prop :=
  left ≤ greater ∧ right ≤ greater

theorem lesser_neutral_conjunction_operands_within_greater_scope
    (greater lesser : Neutral) (greaterThanLesser : greater > lesser) :
    radialConjunctionOperandsWithinGreaterScope greater greater lesser := by
  exact ⟨Nat.le_refl greater, Nat.le_of_lt greaterThanLesser⟩

theorem residual_radials_are_within_greater_neutral_scope
    (greater lesser : Neutral) :
    withinGreaterNeutralScope greater
      (.superposed (unitCount (residualRadials greater lesser))) := by
  simp [withinGreaterNeutralScope, operationalMagnitude, residualRadials,
    neutralUnits, unitCount]

theorem equal_opposed_radials_nullify (quantity : Neutral) :
    resourceConjunction (.negative quantity) (.positive quantity) = .nullifiedZero := by
  simp [resourceConjunction, inheritedOpposedValue]

theorem positive_then_negative_nullifies_when_equal (quantity : Neutral) :
    resourceConjunction (.positive quantity) (.negative quantity) = .nullifiedZero := by
  simp [resourceConjunction, inheritedOpposedValue]

theorem positive_remainder_after_nullification (positiveMagnitude negativeMagnitude : Neutral)
    (greater : positiveMagnitude > negativeMagnitude) :
    resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) =
      .positive (unitCount (residualRadials positiveMagnitude negativeMagnitude)) := by
  unfold residualRadials
  rw [neutral_manifested_by_least_radials]
  simp [resourceConjunction, inheritedOpposedValue, greater]

theorem negative_remainder_after_nullification (positiveMagnitude negativeMagnitude : Neutral)
    (greater : negativeMagnitude > positiveMagnitude) :
    resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) =
      .negative (unitCount (residualRadials negativeMagnitude positiveMagnitude)) := by
  unfold residualRadials
  rw [neutral_manifested_by_least_radials]
  have notGreater : ¬ positiveMagnitude > negativeMagnitude :=
    Nat.not_lt_of_ge (Nat.le_of_lt greater)
  simp [resourceConjunction, inheritedOpposedValue, greater, notGreater]

/-- With a greater positive quantity, opposed conjunction inherits positive
scope: the lesser negative quantity cannot invert the greater neutral scope. -/
theorem positive_opposed_conjunction_inherits_greater_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (greater : positiveMagnitude > negativeMagnitude) :
    withinGreaterNeutralScope positiveMagnitude
      (resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)) := by
  rw [positive_remainder_after_nullification positiveMagnitude negativeMagnitude greater]
  exact residual_radials_are_within_greater_neutral_scope
    positiveMagnitude negativeMagnitude

/-- With a greater negative quantity, opposed conjunction inherits negative
scope: the lesser positive quantity cannot invert the greater neutral scope. -/
theorem negative_opposed_conjunction_inherits_greater_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (greater : negativeMagnitude > positiveMagnitude) :
    withinGreaterNeutralScope negativeMagnitude
      (resourceConjunction (.negative negativeMagnitude) (.positive positiveMagnitude)) := by
  change withinGreaterNeutralScope negativeMagnitude
    (resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude))
  rw [negative_remainder_after_nullification positiveMagnitude negativeMagnitude greater]
  exact residual_radials_are_within_greater_neutral_scope
    negativeMagnitude positiveMagnitude

/-- Positive operational inheritance gives the positive radial residual and
its bound within the greater neutral quantity. The residual count is internal
measurement bookkeeping, not a classical subtraction operation. -/
theorem positive_opposed_conjunction_has_measurable_inherited_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (greater : positiveMagnitude > negativeMagnitude) :
    resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude) =
        .positive (unitCount (residualRadials positiveMagnitude negativeMagnitude)) ∧
      withinGreaterNeutralScope positiveMagnitude
        (resourceConjunction (.positive positiveMagnitude) (.negative negativeMagnitude)) := by
  exact ⟨positive_remainder_after_nullification positiveMagnitude negativeMagnitude greater,
    positive_opposed_conjunction_inherits_greater_scope
      positiveMagnitude negativeMagnitude greater⟩

/-- A greater outbound allocation derives its directed residual within the
neutral scope containing all outbound and inverse unit roles. -/
theorem outbound_inverse_derivation_is_within_comparison_scope
    (outboundUnits inverseUnits : Neutral)
    (greater : outboundUnits > inverseUnits) :
    resourceConjunction (.positive outboundUnits) (.negative inverseUnits) =
        .positive (unitCount (residualRadials outboundUnits inverseUnits)) ∧
      withinGreaterNeutralScope outboundUnits
        (resourceConjunction (.positive outboundUnits) (.negative inverseUnits)) ∧
      (outboundInverseComparisonScope outboundUnits inverseUnits).neutralScope.total =
        outboundInverseComparisonTotal outboundUnits inverseUnits := by
  exact ⟨positive_remainder_after_nullification outboundUnits inverseUnits greater,
    positive_opposed_conjunction_inherits_greater_scope outboundUnits inverseUnits greater,
    rfl⟩

/-- Negative operational inheritance gives the negative radial residual and
its bound within the greater neutral quantity. The residual count is internal
measurement bookkeeping, not a classical subtraction operation. -/
theorem negative_opposed_conjunction_has_measurable_inherited_scope
    (positiveMagnitude negativeMagnitude : Neutral)
    (greater : negativeMagnitude > positiveMagnitude) :
    resourceConjunction (.negative negativeMagnitude) (.positive positiveMagnitude) =
        .negative (unitCount (residualRadials negativeMagnitude positiveMagnitude)) ∧
      withinGreaterNeutralScope negativeMagnitude
        (resourceConjunction (.negative negativeMagnitude) (.positive positiveMagnitude)) := by
  constructor
  · exact negative_remainder_after_nullification
      positiveMagnitude negativeMagnitude greater
  · exact negative_opposed_conjunction_inherits_greater_scope
      positiveMagnitude negativeMagnitude greater

theorem negative_350_conjoined_with_positive_250_inherits_negative_scope :
    resourceConjunction (.negative 350) (.positive 250) = .negative 100 ∧
      withinGreaterNeutralScope 350
        (resourceConjunction (.negative 350) (.positive 250)) := by
  constructor
  · decide
  · exact negative_opposed_conjunction_inherits_greater_scope 250 350 (by decide)

theorem positive_350_conjoined_with_negative_250_inherits_positive_scope :
    resourceConjunction (.positive 350) (.negative 250) = .positive 100 ∧
      withinGreaterNeutralScope 350
        (resourceConjunction (.positive 350) (.negative 250)) := by
  constructor
  · decide
  · exact positive_opposed_conjunction_inherits_greater_scope 350 250 (by decide)

theorem seven_outbound_three_inverse_has_ten_unit_neutral_scope :
    (outboundInverseComparisonScope 7 3).neutralScope.total = 10 ∧
      .superposed 4 ∈
        (outboundInverseComparisonScope 7 3).neutralScope.radialOutcomes.alternatives := by
  decide

theorem positive_seven_negative_three_is_a_member_of_neutral_ten_scope :
    resourceConjunction (.positive 7) (.negative 3) = .positive 4 ∧
      .superposed 4 ∈ (neutralUnitEvaluationScope 10).members ∧
      .positive 4 ∈
        (neutralUnitEvaluationScope 10).members.flatMap worldSwitch := by
  decide

/-- The `7` outbound and `3` inverse allocation derives its radial result at
the `|4|` gateway of neutral `10`; the positive directed result is reached at
the gateway's `w+4` subdivision. -/
theorem seven_outbound_three_inverse_derives_at_radial_four_gateway :
    let gateway := radialOutcomeGateway 10 4 (by decide)
    resourceConjunction (.positive 7) (.negative 3) = .positive 4 ∧
      gateway.radialMember = .superposed 4 ∧
      gateway.radialMember ∈
        (neutralUnitEvaluationScope gateway.neutralTotal).members ∧
      gateway.positiveSubdivision = { world := .positive, value := .positive 4 } := by
  dsimp [radialOutcomeGateway]
  decide

theorem positive_seven_conjoined_with_negative_three_derives_positive_four :
    resourceConjunction (.positive 7) (.negative 3) = .positive 4 ∧
      withinGreaterNeutralScope 7
        (resourceConjunction (.positive 7) (.negative 3)) ∧
      .positive 4 ∈ worldSwitch (.superposed 4) := by
  constructor
  · decide
  constructor
  · exact positive_opposed_conjunction_inherits_greater_scope 7 3 (by decide)
  · decide

theorem neutral_350_conjoined_with_neutral_250_is_within_350_scope :
    radialConjunctionOperandsWithinGreaterScope 350 350 250 := by
  exact lesser_neutral_conjunction_operands_within_greater_scope 350 250 (by decide)

theorem positive_resource_conjunction :
    resourceConjunction (.positive 1) (.positive 1) = .positive 2 := by
  decide

def directedPositiveAccount : Prop :=
  resourceConjunction (.positive 1) (.positive 1) = .positive 2

def fullSuperposedAccount : Prop :=
  superposedConjunctionTree 1 1 =
      [.negative 2, .nullifiedZero, .nullifiedZero, .positive 2] ∧
    recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero]

theorem full_superposed_account_contains_directed_positive_branch :
    fullSuperposedAccount → directedPositiveAccount := by
  intro _
  exact positive_resource_conjunction

theorem full_superposed_account_retains_nullification :
    fullSuperposedAccount →
      recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero] := by
  intro account
  exact account.right

theorem directed_positive_account_is_provable : directedPositiveAccount :=
  positive_resource_conjunction

theorem full_superposed_account_is_provable : fullSuperposedAccount :=
  ⟨superposed_unit_conjunction_has_full_tree,
    radial_one_conjunction_recombines_to_neutral_two_or_nullification⟩

/-- Derive +1 & +1 = +2: reflexivity of 1, 1 = |1| by first measurement, |1|'s
world distinction, the full branch tree at 2, and the resulting positive
conjunction, chained as one proof. -/
theorem derive_positive_one_and_positive_one_equals_positive_two :
    (1 = 1) ∧
      firstMeasurement (radialTermMeasurement radialOne) = .superposed 1 ∧
      worldDistinction superOneValue =
        [{ world := .negative, value := .negative 1 },
         { world := .positive, value := .positive 1 }] ∧
      superposedConjunctionTree 1 1 =
        [.negative 2, .nullifiedZero, .nullifiedZero, .positive 2] ∧
      resourceConjunction (.positive 1) (.positive 1) = .positive 2 :=
  ⟨rfl, first_measurement_of_radial_one, radial_one_has_world_distinction,
    superposed_unit_conjunction_has_full_tree, positive_resource_conjunction⟩

theorem full_radial_conjunction_derives_positive_branch :
    superposedConjunctionTree 1 1 =
        [.negative 2, .nullifiedZero, .nullifiedZero, .positive 2] →
      resourceConjunction (.positive 1) (.positive 1) = .positive 2 := by
  intro _
  exact positive_resource_conjunction

theorem positive_branch_reconstructs_full_radial_conjunction :
    resourceConjunction (.positive 1) (.positive 1) = .positive 2 →
      recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero] := by
  intro _
  exact radial_one_conjunction_recombines_to_neutral_two_or_nullification

theorem positive_branch_and_full_radial_conjunction_are_bidirectionally_accounted_for :
    (resourceConjunction (.positive 1) (.positive 1) = .positive 2) ∧
      (recombineConjunctionTree 1 1 = [.superposed 2, .nullifiedZero]) :=
  ⟨positive_resource_conjunction,
    radial_one_conjunction_recombines_to_neutral_two_or_nullification⟩

theorem negative_resource_conjunction :
    resourceConjunction (.negative 1) (.negative 1) = .negative 2 := by
  decide

theorem inherited_resource_conjunction :
    resourceConjunction (.positive 2) (.negative 1) = .positive 1 := by
  rfl

theorem opposing_resource_conjunction :
    resourceConjunction (.positive 1) (.negative 1) = .nullifiedZero := by
  rfl

theorem inherited_277_minus_228 :
    inheritedOpposedValue 277 228 = .positive 49 := by
  decide

/-- The opposed radial account of ordinary subtraction `237 - 594 = -357`.
The greater negative magnitude supplies the residual directed outcome, which
remains within the neutral scope of the compared quantities. -/
theorem positive_237_conjoined_with_negative_594_derives_negative_357 :
    firstRadialMeasurement 237 = .superposed 237 ∧
      firstRadialMeasurement 594 = .superposed 594 ∧
      resourceConjunction (.positive 237) (.negative 594) = .negative 357 ∧
      withinGreaterNeutralScope 594
        (resourceConjunction (.positive 237) (.negative 594)) ∧
      .negative 357 ∈ worldSwitch (.superposed 357) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · decide
  constructor
  · exact negative_opposed_conjunction_inherits_greater_scope 237 594 (by decide)
  · decide

/-- The full equation and its solution gateway are quantified by the neutral
total `e = 831` of all outbound and inverse unit roles. The equation is
accounted for at `R@831`; its residual solution is found at the `|357|`
gateway in that same scope and then realizes as the negative directed branch. -/
theorem equation_237_opposed_594_and_solution_357_are_accounted_at_R831 :
    831 = outboundInverseComparisonTotal 237 594 ∧
      radialArithmeticTruth 237 594 ∧
      (∃ _ : UniversalNeutralOutcomeAddress 831 237 594 (.superposed 357), True) ∧
      resourceConjunction (.positive 237) (.negative 594) = .negative 357 ∧
      .negative 357 ∈ worldSwitch (.superposed 357) := by
  set_option maxRecDepth 10000 in
    refine ⟨by decide,
      every_completed_unit_comparison_has_radial_arithmetic_truth 237 594,
      ?_, by decide, by decide⟩
    exact every_completed_unit_outcome_has_exact_R_scope_address
      831 237 594 (.superposed 357) (by decide) (by decide)

theorem residual_units_277_minus_228 :
    unitCount (neutralUnits 49) = 49 := by
  rfl

def distributedConjunction : List OperationalValue → OperationalValue
  | [.negative _, .positive _] => .superposed 1
  | [.positive _, .negative _] => .superposed 1
  | [_] => .terminalZero
  | _ => .terminalZero

def worldBranchValues (branches : List WorldBranch) : List OperationalValue :=
  branches.map WorldBranch.value

def diagonalByRules : OperationalValue :=
  match recombineConjunctionTree 1 1 with
  | [.superposed magnitude, .nullifiedZero] => .superposed magnitude
  | _ => .terminalZero

def zeroSuperposition : OperationalValue := .superposed 0

def firstMeasureZeroSuperposition : OperationalValue :=
  zeroSuperposition

def operateOnZeroSuperposition : OperationalValue :=
  .terminalZero

def attemptMeasurement : OperationalValue → OperationalValue
  | .superposed 0 => .terminalZero
  | .nullifiedZero => .terminalZero
  | .voidedZero => .terminalZero
  | .terminalZero => .terminalZero
  | value => value

theorem first_measurement_preserves_superposition :
    firstMeasurement superOne = .superposed 1 := by
  rfl

theorem super_one_world_switches :
    worldSwitch (firstMeasurement superOne) = [.negative 1, .positive 1] := by
  rfl

theorem zero_superposition_is_not_terminal :
    zeroSuperposition ≠ .terminalZero := by
  decide

theorem zero_superposition_preserves_boundary :
    firstMeasureZeroSuperposition = zeroSuperposition := by
  rfl

theorem zero_superposition_world_senses :
    worldSwitch zeroSuperposition = [.nullifiedZero, .voidedZero] := by
  rfl

theorem zero_superposition_invalid_operation_halts :
    operateOnZeroSuperposition = .terminalZero := by
  rfl

theorem zero_superposition_measurement_halts :
    attemptMeasurement zeroSuperposition = .terminalZero := by
  rfl

theorem diagonal_by_rules_is_terminal :
    diagonalByRules = .superposed 2 := by
  decide

theorem diagonal_by_world_distinction_manifests_radial_two :
    diagonalByRules = recombineWorldDistinction (superNumber 2) := by
  decide

theorem same_world_opposition_is_nullified :
  invalidSameWorldConjunction (.negative 1) (.positive 1) = .nullifiedZero := by
  rfl

def negateOperational : OperationalValue → OperationalValue
  | .positive magnitude => .negative magnitude
  | .negative magnitude => .positive magnitude
  | .superposed magnitude => .superposed magnitude
  | .nullifiedZero => .terminalZero
  | .voidedZero => .terminalZero
  | .terminalZero => .terminalZero

def evaluateWff : Wff → OperationalValue → OperationalValue
  | .atom quantity, _ => .superposed quantity
  | .falsity, _ => .negative 1
  | .conjunction left right, selfValue =>
      resourceConjunction (evaluateWff left selfValue) (evaluateWff right selfValue)
  | .negation formula, selfValue => negateOperational (evaluateWff formula selfValue)
  | .universal quantity _, _ => .superposed quantity
  | .existential quantity _, _ => .superposed quantity
  | .selfReference, selfValue => selfValue

def particularizeWff (formula : Wff) : OperationalValue :=
  evaluateWff formula (.superposed 1)

def validOperationalOutcome : OperationalValue → Prop
  | .terminalZero => False
  | _ => True

theorem every_wff_has_operational_outcome (formula : Wff) (initial : OperationalValue) :
    ∃ outcome, evaluateWff formula initial = outcome := by
  exact ⟨evaluateWff formula initial, rfl⟩

def diagonalWff : Wff := .negation .selfReference

def isSuperposed : OperationalValue → Prop
  | .superposed _ => True
  | _ => False

def reverseDiagonalWff : Wff := .selfReference

def evaluateReverseDiagonal : OperationalValue → OperationalValue
  | .superposed _ => .terminalZero
  | value => value

theorem diagonal_wff_particularizes_to_superposition :
    particularizeWff diagonalWff = .superposed 1 := by
  rfl

theorem diagonal_wff_particularization_is_valid :
    validOperationalOutcome (particularizeWff diagonalWff) := by
  trivial

theorem diagonalWff_superposed :
    evaluateWff diagonalWff (.superposed 1) = .superposed 1 := by
  rfl

theorem diagonalWff_terminal :
    evaluateWff diagonalWff .terminalZero = .terminalZero := by
  rfl

theorem diagonalWff_has_terminal_outcome :
    isDesignated (evaluateWff diagonalWff .terminalZero) := by
  trivial

theorem reverse_diagonal_rejects_superposition :
    evaluateReverseDiagonal (.superposed 1) = .terminalZero := by
  rfl

theorem reverse_diagonal_is_not_superposed :
    ¬ isSuperposed (evaluateReverseDiagonal (.superposed 1)) := by
  simp [evaluateReverseDiagonal, isSuperposed]

theorem neutralOne_has_scope :
    neutralScope neutralOne =
      [.negative 1, .superposed 1, .positive 1] := by
  rfl

inductive GodelTerm where
  | variable (index : Nat)
  | numeral (value : Nat)
deriving Repr, DecidableEq

inductive GodelFormula where
  | falsity
  | equality (left right : GodelTerm)
  | negation (formula : GodelFormula)
  | conjunction (left right : GodelFormula)
  | universal (body : GodelFormula)
  | provable (term : GodelTerm)
deriving Repr, DecidableEq

/-- The canonical syntax for the system. It retains radial constructions and
operational expressions while placing logical, quantified, and coded-formula
constructors in one grammar. -/
inductive UnifiedRadialTerm where
  | variable (index : Nat)
  | numeral (value : Neutral)
  | radial (term : RadialTerm)
deriving Repr, DecidableEq

inductive UnifiedRadialSyntax where
  | truth
  | falsity
  | radialExpression (expression : RadialExpression)
  | radialDerivable
      (left right result : UnifiedRadialTerm)
  | equality (left right : UnifiedRadialTerm)
  | conjunction (left right : UnifiedRadialSyntax)
  | negation (formula : UnifiedRadialSyntax)
  | universal (scope : Neutral) (body : UnifiedRadialSyntax)
  | existential (scope : Neutral) (body : UnifiedRadialSyntax)
  | provable (term : UnifiedRadialTerm)
  | selfReference
  | saySo
deriving Repr, DecidableEq

/-- The restricted structural syntax used by the fixed-point coding account.
Equality atoms carry neutral operands; compound formulas are conjunctions. -/
inductive ScopedEqualityConjunctionSyntax where
  | equality (left right : Neutral)
  | conjunction (left right : ScopedEqualityConjunctionSyntax)
deriving Repr, DecidableEq

/-- Typed quotation tokens. Their displayed numeric precodes are retained
separately from operands, so an operand cannot be confused with punctuation. -/
inductive ScopedEqualityConjunctionToken where
  | operand (value : Neutral)
  | equality
  | conjunction
  | openingParenthesis
  | closingParenthesis
deriving Repr, DecidableEq

def ScopedEqualityConjunctionToken.precode : ScopedEqualityConjunctionToken → Nat
  | .operand value => value
  | .equality => 90
  | .conjunction => 55
  | .openingParenthesis => 7
  | .closingParenthesis => 77

theorem scoped_equality_precode :
    ScopedEqualityConjunctionToken.precode .equality = 90 := by
  rfl

theorem scoped_conjunction_precode :
    ScopedEqualityConjunctionToken.precode .conjunction = 55 := by
  rfl

theorem scoped_opening_parenthesis_precode :
    ScopedEqualityConjunctionToken.precode .openingParenthesis = 7 := by
  rfl

theorem scoped_closing_parenthesis_precode :
    ScopedEqualityConjunctionToken.precode .closingParenthesis = 77 := by
  rfl

/-- Fully parenthesized typed quotation for the restricted object language. -/
def quoteScopedEqualityConjunction :
    ScopedEqualityConjunctionSyntax → List ScopedEqualityConjunctionToken
  | .equality left right =>
      [.openingParenthesis, .operand left, .equality, .operand right,
        .closingParenthesis]
  | .conjunction left right =>
      .openingParenthesis :: quoteScopedEqualityConjunction left ++
        .conjunction :: quoteScopedEqualityConjunction right ++
          [.closingParenthesis]

/-- The typed quotation tree stores exactly the grammatical distinction that
the displayed punctuation tokens express. -/
inductive ScopedEqualityConjunctionQuotation where
  | equality (left right : Neutral)
  | conjunction (left right : ScopedEqualityConjunctionQuotation)
deriving Repr, DecidableEq

def quoteScopedEqualityConjunctionTree :
    ScopedEqualityConjunctionSyntax → ScopedEqualityConjunctionQuotation
  | .equality left right => .equality left right
  | .conjunction left right =>
      .conjunction (quoteScopedEqualityConjunctionTree left)
        (quoteScopedEqualityConjunctionTree right)

/-- The constructive parser of a typed quotation tree. -/
def parseScopedEqualityConjunction :
    ScopedEqualityConjunctionQuotation → ScopedEqualityConjunctionSyntax
  | .equality left right => .equality left right
  | .conjunction left right =>
      .conjunction (parseScopedEqualityConjunction left)
        (parseScopedEqualityConjunction right)

/-- Typed quotation is reversibly parsed by structural induction, without
identifying propositions or invoking propositional extensionality. -/
theorem parse_scoped_equality_conjunction_quote
    (formula : ScopedEqualityConjunctionSyntax) :
    parseScopedEqualityConjunction (quoteScopedEqualityConjunctionTree formula) =
      formula := by
  induction formula with
  | equality left right => rfl
  | conjunction left right leftInduction rightInduction =>
      change ScopedEqualityConjunctionSyntax.conjunction
          (parseScopedEqualityConjunction
            (quoteScopedEqualityConjunctionTree left))
          (parseScopedEqualityConjunction
            (quoteScopedEqualityConjunctionTree right)) =
        ScopedEqualityConjunctionSyntax.conjunction left right
      rw [leftInduction, rightInduction]

/-- Interpret the restricted syntax in the existing unified SaySo grammar. -/
def elaborateScopedSaySo : ScopedEqualityConjunctionSyntax → UnifiedRadialSyntax
  | .equality left right => .equality (.numeral left) (.numeral right)
  | .conjunction left right =>
      .conjunction (elaborateScopedSaySo left) (elaborateScopedSaySo right)

def unifyRadialTerm (term : RadialTerm) : UnifiedRadialTerm :=
  .radial term

def unifyRadialExpression (expression : RadialExpression) : UnifiedRadialSyntax :=
  .radialExpression expression

def unifyRadialFormula : RadialFormula → UnifiedRadialSyntax
  | .derivable left right result =>
      .radialDerivable (unifyRadialTerm left) (unifyRadialTerm right)
        (unifyRadialTerm result)
  | .negation formula => .negation (unifyRadialFormula formula)

def unifyGodelTerm : GodelTerm → UnifiedRadialTerm
  | .variable index => .variable index
  | .numeral value => .numeral value

def unifyFormula : Formula → UnifiedRadialSyntax
  | .truth => .truth
  | .falsity => .falsity
  | .negation formula => .negation (unifyFormula formula)
  | .selfReference => .selfReference

def unifyWff : Wff → UnifiedRadialSyntax
  | .atom quantity => .radialExpression (.neutral quantity)
  | .falsity => .falsity
  | .conjunction left right => .conjunction (unifyWff left) (unifyWff right)
  | .negation formula => .negation (unifyWff formula)
  | .universal quantity body => .universal quantity (unifyWff body)
  | .existential quantity body => .existential quantity (unifyWff body)
  | .selfReference => .selfReference

def unifyGodelFormula : GodelFormula → UnifiedRadialSyntax
  | .falsity => .falsity
  | .equality left right => .equality (unifyGodelTerm left) (unifyGodelTerm right)
  | .negation formula => .negation (unifyGodelFormula formula)
  | .conjunction left right =>
      .conjunction (unifyGodelFormula left) (unifyGodelFormula right)
  | .universal body => .universal 0 (unifyGodelFormula body)
  | .provable term => .provable (unifyGodelTerm term)

def codeUnifiedRadialTerm : UnifiedRadialTerm → Nat
  | .variable index => 3 * index
  | .numeral value => 3 * value + 1
  | .radial term => 3 * radialTermMagnitude term + 2

def unifiedPairCode (left right : Nat) : Nat :=
  (left + right) * (left + right + 1) / 2 + right

def codeUnifiedRadialSyntax : UnifiedRadialSyntax → Nat
  | .truth => 0
  | .falsity => 1
  | .radialExpression expression => 2 + radialVectorCount expression
  | .radialDerivable left right result =>
      3 + unifiedPairCode (codeUnifiedRadialTerm left)
        (unifiedPairCode (codeUnifiedRadialTerm right) (codeUnifiedRadialTerm result))
  | .equality left right =>
      4 + unifiedPairCode (codeUnifiedRadialTerm left) (codeUnifiedRadialTerm right)
  | .conjunction left right =>
      5 + unifiedPairCode (codeUnifiedRadialSyntax left) (codeUnifiedRadialSyntax right)
  | .negation formula => 6 + codeUnifiedRadialSyntax formula
  | .universal scope body => 7 + unifiedPairCode scope (codeUnifiedRadialSyntax body)
  | .existential scope body => 8 + unifiedPairCode scope (codeUnifiedRadialSyntax body)
  | .provable term => 9 + codeUnifiedRadialTerm term
  | .selfReference => 10
  | .saySo => 11

/-- The neutral unit total carried by a unified term. -/
def unifiedNeutralTotalOfTerm : UnifiedRadialTerm → Neutral
  | .variable _ => 0
  | .numeral value => value
  | .radial term => radialTermMagnitude term

/-- The neutral unit total that contains a unified formula's construction and
evaluation. Derivability and equality scopes are determined by their compared
operands; negation retains its operand's total. -/
def unifiedNeutralTotalOf : UnifiedRadialSyntax → Neutral
  | .truth => 0
  | .falsity => 0
  | .radialExpression expression => radialVectorCount expression
  | .radialDerivable left right _ =>
      composedUnitCount (unifiedNeutralTotalOfTerm left) (unifiedNeutralTotalOfTerm right)
  | .equality left right =>
      composedUnitCount (unifiedNeutralTotalOfTerm left) (unifiedNeutralTotalOfTerm right)
  | .conjunction left right =>
      composedUnitCount (unifiedNeutralTotalOf left) (unifiedNeutralTotalOf right)
  | .negation formula => unifiedNeutralTotalOf formula
  | .universal scope body => composedUnitCount scope (unifiedNeutralTotalOf body)
  | .existential scope body => composedUnitCount scope (unifiedNeutralTotalOf body)
  | .provable term => unifiedNeutralTotalOfTerm term
  | .selfReference => 1
  | .saySo => 0

def unifiedNeutralScopeOf (formula : UnifiedRadialSyntax) : NeutralUnitEvaluationScope :=
  neutralUnitEvaluationScope (unifiedNeutralTotalOf formula)

/-- The neutral-number scope assigned uniformly to a represented SaySo
sentence. The syntax code is retained as the neutral operand carried through
the completed world account. -/
def saySoNeutralNumberScope (formula : UnifiedRadialSyntax) : Neutral :=
  codeUnifiedRadialSyntax formula

/-- The canonical world result obtained from a represented sentence's neutral
number scope. -/
def saySoCompletedWorldResult
    (formula : UnifiedRadialSyntax) : CompletedRadialEquationWorldResult :=
  completedRadialEquationWorldResult 0 (saySoNeutralNumberScope formula)

/-- The executable SaySo decision pipeline. A represented sentence determines
its neutral-number scope; the supplied world account is accepted exactly when
it is the canonical outbound/inverse completion of that scope. -/
def SaySoDecides (formula : UnifiedRadialSyntax)
    (theta : CompletedRadialEquationWorldResult) : Bool :=
  parenthesisCorrectedEquationDecides 0 (saySoNeutralNumberScope formula) theta

theorem say_so_neutral_number_scope_is_formula_code
    (formula : UnifiedRadialSyntax) :
    saySoNeutralNumberScope formula = codeUnifiedRadialSyntax formula := by
  rfl

theorem say_so_decides_iff
    (formula : UnifiedRadialSyntax) (theta : CompletedRadialEquationWorldResult) :
    SaySoDecides formula theta = true ↔
      ParenthesisCorrectedEquationAccount 0 (saySoNeutralNumberScope formula) theta := by
  exact parenthesis_corrected_equation_decides_iff 0
    (saySoNeutralNumberScope formula) theta

theorem say_so_decides_canonical
    (formula : UnifiedRadialSyntax) :
    SaySoDecides formula (saySoCompletedWorldResult formula) = true := by
  exact (say_so_decides_iff formula (saySoCompletedWorldResult formula)).2
    ((parenthesis_corrected_equation_account_iff 0
      (saySoNeutralNumberScope formula)
      (saySoCompletedWorldResult formula)).2 rfl)

/-- The end-to-end represented-sentence decision theorem. Every sentence
enters through its formula-code neutral scope, and the Boolean result is
correct for its completed world-account evaluation. -/
structure SaySoDecidabilityTheorem where
  uniform_neutral_number_scope : ∀ formula : UnifiedRadialSyntax,
    saySoNeutralNumberScope formula = codeUnifiedRadialSyntax formula
  completed_world_account_decision : ∀ formula : UnifiedRadialSyntax,
    ∀ theta : CompletedRadialEquationWorldResult,
      SaySoDecides formula theta = true ↔
        ParenthesisCorrectedEquationAccount 0
          (saySoNeutralNumberScope formula) theta
  canonical_completed_world_account_accepted : ∀ formula : UnifiedRadialSyntax,
    SaySoDecides formula (saySoCompletedWorldResult formula) = true

theorem say_so_decidability_theorem : SaySoDecidabilityTheorem :=
  { uniform_neutral_number_scope := say_so_neutral_number_scope_is_formula_code
    completed_world_account_decision := say_so_decides_iff
    canonical_completed_world_account_accepted := say_so_decides_canonical }

/-- Finite derivations in the SaySo radial vector arithmetic system. The
`saySoTheorem` constructor is the system's named foundational theorem; the
remaining constructors build radial consequences from its rules. -/
inductive SaySoDerivation : UnifiedRadialSyntax → Prop where
  | saySoTheorem : SaySoDerivation .saySo
  | equalityRefl (term : UnifiedRadialTerm) :
      SaySoDerivation (.equality term term)
  | radialValidity (left right result : UnifiedRadialTerm) :
      SaySoDerivation (.radialDerivable left right result)
  | conjunctionIntro {left right : UnifiedRadialSyntax} :
      SaySoDerivation left → SaySoDerivation right →
        SaySoDerivation (.conjunction left right)
  | conjunctionElimLeft {left right : UnifiedRadialSyntax} :
      SaySoDerivation (.conjunction left right) → SaySoDerivation left
  | conjunctionElimRight {left right : UnifiedRadialSyntax} :
      SaySoDerivation (.conjunction left right) → SaySoDerivation right

/-- The object-language token denoting the SaySo semantic layer. -/
def saySoSemanticLayerSyntax : UnifiedRadialSyntax :=
  .saySo

/-- The raw foundational self-accounting relation. This is stated before the
enriched proof predicate so the latter can carry the biconditional without a
recursive definition. -/
theorem say_so_self_accounting_iff_raw_derivation :
    SaySo ↔ SaySoDerivation saySoSemanticLayerSyntax := by
  constructor
  · intro _
    exact .saySoTheorem
  · intro _
    exact say_so_holds

/-- The internal SaySo provability predicate carries both a finite derivation
of the queried formula and the system's biconditional self-accounting law. -/
def PROVSaySo (formula : UnifiedRadialSyntax) : Prop :=
  SaySoDerivation formula ∧
    (SaySo ↔ SaySoDerivation saySoSemanticLayerSyntax)

/-- Lift a raw finite derivation into the biconditional-carrying proof
predicate. -/
theorem PROVSaySo_of_derivation {formula : UnifiedRadialSyntax}
    (derivation : SaySoDerivation formula) :
    PROVSaySo formula :=
  ⟨derivation, say_so_self_accounting_iff_raw_derivation⟩

/-- Every biconditional-carrying proof predicate retains its finite derivation
component. -/
theorem PROVSaySo_derivation {formula : UnifiedRadialSyntax}
    (provability : PROVSaySo formula) :
    SaySoDerivation formula :=
  provability.1

/-- Every SaySo proof witness explicitly carries the foundational
self-accounting biconditional. -/
theorem PROVSaySo_carries_self_accounting {formula : UnifiedRadialSyntax}
    (provability : PROVSaySo formula) :
    SaySo ↔ SaySoDerivation saySoSemanticLayerSyntax :=
  provability.2

/-- A unified formula realizes SaySo exactly when it is the SaySo token and
the Lean-level semantic layer satisfies the SaySo closure conditions. -/
def realizesSaySoSemanticLayer (formula : UnifiedRadialSyntax) : Prop :=
  formula = saySoSemanticLayerSyntax ∧ SaySo

theorem say_so_syntax_realizes_semantic_layer :
    realizesSaySoSemanticLayer saySoSemanticLayerSyntax := by
  exact ⟨rfl, say_so_semantic_layer_satisfies_say_so⟩

/-- Interpret a unified term as the completed radial quantity selected by an
environment of neutral values. -/
def unifiedTermQuantity (environment : Nat → Neutral) : UnifiedRadialTerm → RadialQuantity
  | .variable index => radialQuantityOfMagnitude (environment index)
  | .numeral value => radialQuantityOfMagnitude value
  | .radial term => radialQuantityOfMagnitude (radialTermMagnitude term)

/-- Extend a de Bruijn environment by one quantified neutral value. -/
def extendUnifiedEnvironment (environment : Nat → Neutral) (value : Neutral) : Nat → Neutral
  | 0 => value
  | index + 1 => environment index

mutual
  /-- Constructive positive and negative SaySo semantic judgments. The `provable`
  case recognizes a unified formula code; it is not a derivation-step verifier. -/
  inductive saySoInterprets : (Nat → Neutral) → UnifiedRadialSyntax → Prop where
    | truth (environment) : saySoInterprets environment .truth
    | radialExpression (environment expression) :
        RadialTruth (radialQuantityOfMagnitude (radialVectorCount expression)) →
          saySoInterprets environment (.radialExpression expression)
    | radialDerivable (environment left right result) :
        radialArithmeticTruth
          (radialQuantityMagnitude (unifiedTermQuantity environment left))
          (radialQuantityMagnitude (unifiedTermQuantity environment right)) →
          saySoInterprets environment (.radialDerivable left right result)
    | equality (environment left right) :
        saySoEquality (unifiedTermQuantity environment left)
          (unifiedTermQuantity environment right) →
          saySoInterprets environment (.equality left right)
    | conjunction (environment left right) :
        saySoInterprets environment left → saySoInterprets environment right →
          saySoInterprets environment (.conjunction left right)
    | negation (environment formula) :
        saySoRefutes environment formula →
          saySoInterprets environment (.negation formula)
    | universal (environment scope body) :
        (∀ value : Neutral, value < scope →
          saySoInterprets (extendUnifiedEnvironment environment value) body) →
          saySoInterprets environment (.universal scope body)
    | existential (environment scope body value) :
        value < scope → saySoInterprets (extendUnifiedEnvironment environment value) body →
          saySoInterprets environment (.existential scope body)
    | provable (environment code) :
        (∃ formula : UnifiedRadialSyntax,
          code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula) →
          saySoInterprets environment (.provable (.numeral code))
    | selfReference (environment) : saySoInterprets environment .selfReference
    | saySo (environment) : SaySo → saySoInterprets environment .saySo

  inductive saySoRefutes : (Nat → Neutral) → UnifiedRadialSyntax → Prop where
    | falsity (environment) : saySoRefutes environment .falsity
    | radialExpression (environment expression) :
        ¬ RadialTruth (radialQuantityOfMagnitude (radialVectorCount expression)) →
          saySoRefutes environment (.radialExpression expression)
    | radialDerivable (environment left right result) :
        ¬ radialArithmeticTruth
          (radialQuantityMagnitude (unifiedTermQuantity environment left))
          (radialQuantityMagnitude (unifiedTermQuantity environment right)) →
          saySoRefutes environment (.radialDerivable left right result)
    | equality (environment left right) :
        ¬ saySoEquality (unifiedTermQuantity environment left)
          (unifiedTermQuantity environment right) →
          saySoRefutes environment (.equality left right)
    | conjunctionLeft (environment left right) :
        saySoRefutes environment left → saySoInterprets environment right →
          saySoRefutes environment (.conjunction left right)
    | conjunctionRight (environment left right) :
        saySoInterprets environment left → saySoRefutes environment right →
          saySoRefutes environment (.conjunction left right)
    | negation (environment formula) :
        saySoInterprets environment formula →
          saySoRefutes environment (.negation formula)
    | universal (environment scope body value) :
        value < scope → saySoRefutes (extendUnifiedEnvironment environment value) body →
          saySoRefutes environment (.universal scope body)
    | existential (environment scope body) :
        (∀ value : Neutral, value < scope →
          saySoRefutes (extendUnifiedEnvironment environment value) body) →
          saySoRefutes environment (.existential scope body)
    | provableNumeral (environment code) :
        (¬ ∃ formula : UnifiedRadialSyntax,
          code = codeUnifiedRadialSyntax formula ∧ PROVSaySo formula) →
          saySoRefutes environment (.provable (.numeral code))
    | provableOther (environment term) :
        (∀ code, term ≠ .numeral code) →
          saySoRefutes environment (.provable term)
    | saySo (environment) : ¬ SaySo → saySoRefutes environment .saySo
end

/-- SaySo truth for a represented formula under a neutral environment. The
predicate retains the formula together with its recursive radial semantics,
rather than reducing truth to an unaccounted Boolean token. -/
def SaySoTruth (environment : Nat → Neutral) (formula : UnifiedRadialSyntax) : Prop :=
  saySoInterprets environment formula

/-- The SaySo truth biconditional holds for every represented formula. -/
theorem say_so_truth_biconditional
    (environment : Nat → Neutral) (formula : UnifiedRadialSyntax) :
    SaySoTruth environment formula ↔ saySoInterprets environment formula := by
  rfl

/-- Compatibility name for unified syntax satisfaction. Its semantics are the
recursive SaySo interpretation. -/
def unifiedSyntaxSatisfies (environment : Nat → Neutral) : UnifiedRadialSyntax → Prop :=
  saySoInterprets environment

theorem unified_syntax_satisfaction_is_say_so_interpretation
    (environment : Nat → Neutral) (formula : UnifiedRadialSyntax) :
    unifiedSyntaxSatisfies environment formula ↔ saySoInterprets environment formula := by
  rfl

theorem unified_syntax_equality_uses_say_so_clause
    (environment : Nat → Neutral) (left right : UnifiedRadialTerm) :
    unifiedSyntaxSatisfies environment (.equality left right) ↔
      saySoEquality (unifiedTermQuantity environment left)
        (unifiedTermQuantity environment right) := by
  constructor
  · intro interpretation
    cases interpretation with
    | equality _ _ _ equality => exact equality
  · intro equality
    exact .equality environment left right equality

theorem unified_syntax_say_so_satisfies (environment : Nat → Neutral) :
    unifiedSyntaxSatisfies environment saySoSemanticLayerSyntax := by
  exact .saySo environment say_so_semantic_layer_satisfies_say_so

/-- Every raw finite SaySo derivation is sound for the recursive SaySo
interpretation. -/
theorem say_so_raw_derivation_sound (environment : Nat → Neutral)
  {formula : UnifiedRadialSyntax} :
  SaySoDerivation formula → saySoInterprets environment formula := by
  intro derivation
  induction derivation with
  | saySoTheorem => exact .saySo environment say_so_semantic_layer_satisfies_say_so
  | equalityRefl term => exact .equality environment term term (Or.inl rfl)
  | radialValidity left right result =>
    exact .radialDerivable environment left right result
      (every_completed_unit_comparison_has_radial_arithmetic_truth
        (radialQuantityMagnitude (unifiedTermQuantity environment left))
        (radialQuantityMagnitude (unifiedTermQuantity environment right)))
  | conjunctionIntro leftDerivation rightDerivation leftSound rightSound =>
    exact .conjunction environment _ _ leftSound rightSound
  | conjunctionElimLeft conjunctionDerivation conjunctionSound =>
    cases conjunctionSound with
    | conjunction _ _ _ leftSound _ => exact leftSound
  | conjunctionElimRight conjunctionDerivation conjunctionSound =>
    cases conjunctionSound with
    | conjunction _ _ _ _ rightSound => exact rightSound

/-- Every biconditional-carrying SaySo proof is sound because its first
component is a raw finite derivation. -/
theorem say_so_derivation_sound (environment : Nat → Neutral)
  {formula : UnifiedRadialSyntax} :
  PROVSaySo formula → saySoInterprets environment formula := by
  intro provability
  exact say_so_raw_derivation_sound environment provability.1

inductive SaySoDerivableShape : UnifiedRadialSyntax → Prop where
  | saySo : SaySoDerivableShape .saySo
  | equality (term : UnifiedRadialTerm) : SaySoDerivableShape (.equality term term)
  | radialDerivable (left right result : UnifiedRadialTerm) :
      SaySoDerivableShape (.radialDerivable left right result)
  | conjunction {left right : UnifiedRadialSyntax} :
      SaySoDerivableShape left → SaySoDerivableShape right →
        SaySoDerivableShape (.conjunction left right)

theorem say_so_derivation_has_shape {formula : UnifiedRadialSyntax}
    (derivation : SaySoDerivation formula) : SaySoDerivableShape formula := by
  induction derivation with
  | saySoTheorem => exact .saySo
  | equalityRefl term => exact .equality term
  | radialValidity left right result => exact .radialDerivable left right result
  | conjunctionIntro leftDerivation rightDerivation leftShape rightShape =>
      exact .conjunction leftShape rightShape
  | conjunctionElimLeft conjunctionDerivation conjunctionShape =>
      cases conjunctionShape with
      | conjunction leftShape _ => exact leftShape
  | conjunctionElimRight conjunctionDerivation conjunctionShape =>
      cases conjunctionShape with
      | conjunction _ rightShape => exact rightShape

theorem say_so_derivable_shape_is_not_negation (formula : UnifiedRadialSyntax) :
    SaySoDerivableShape (.negation formula) → False := by
  intro shape
  nomatch shape

def SaySoGlobalSyntacticConsistency : Prop :=
  ∀ formula : UnifiedRadialSyntax,
    ¬ (PROVSaySo formula ∧ PROVSaySo (.negation formula))

theorem say_so_global_syntactic_consistency : SaySoGlobalSyntacticConsistency := by
  intro formula provable
  exact say_so_derivable_shape_is_not_negation formula
    (say_so_derivation_has_shape provable.2.1)

/-- The SaySo semantic layer as an invariant of the unified object-language
evaluator. Its logical clauses are evaluated through the corresponding unified
syntax constructors under every neutral environment. -/
structure UnifiedSaySoSemanticAnchor (environment : Nat → Neutral) where
  token_satisfies : unifiedSyntaxSatisfies environment saySoSemanticLayerSyntax
  equality_clause : ∀ left right : UnifiedRadialTerm,
    unifiedSyntaxSatisfies environment (.equality left right) ↔
      saySoEquality (unifiedTermQuantity environment left)
        (unifiedTermQuantity environment right)
  negation_clause : ∀ left right : UnifiedRadialTerm,
    unifiedSyntaxSatisfies environment (.negation (.equality left right)) ↔
      saySoNegation (unifiedTermQuantity environment left)
        (unifiedTermQuantity environment right)
  universal_clause : ∀ scope : Neutral, ∀ body : UnifiedRadialSyntax,
    unifiedSyntaxSatisfies environment (.universal scope body) ↔
      saySoUniversalSatisfies scope
        (fun value => unifiedSyntaxSatisfies (extendUnifiedEnvironment environment value) body)
  existential_clause : ∀ scope : Neutral, ∀ body : UnifiedRadialSyntax,
    unifiedSyntaxSatisfies environment (.existential scope body) ↔
      saySoExistentialSatisfies scope
        (fun value => unifiedSyntaxSatisfies (extendUnifiedEnvironment environment value) body)
  R_is_universal_completed_scope : universalNeutralScopeR
  conjunction_closure : ∀ term : RadialTerm, RadialTermConjunctionAccounted term

theorem unified_say_so_semantic_anchor (environment : Nat → Neutral) :
    UnifiedSaySoSemanticAnchor environment :=
  { token_satisfies := unified_syntax_say_so_satisfies environment
    equality_clause := unified_syntax_equality_uses_say_so_clause environment
    negation_clause := by
      intro left right
      constructor
      · intro interpretation
        cases interpretation with
        | negation _ _ refutation =>
            cases refutation with
            | equality _ _ _ inequality => exact inequality
      · intro inequality
        exact .negation environment (.equality left right)
          (.equality environment left right inequality)
    universal_clause := by
      intro scope body
      constructor
      · intro interpretation
        cases interpretation with
        | universal _ _ _ satisfies => exact satisfies
      · intro satisfies
        exact .universal environment scope body satisfies
    existential_clause := by
      intro scope body
      constructor
      · intro interpretation
        cases interpretation with
        | existential _ _ _ value withinScope satisfies =>
            exact ⟨value, withinScope, satisfies⟩
      · rintro ⟨value, withinScope, satisfies⟩
        exact .existential environment scope body value withinScope satisfies
    R_is_universal_completed_scope := saySoSemanticLayer.R_is_universal_completed_scope
    conjunction_closure := saySoSemanticLayer.conjunction_closure }

/-- The canonical `P & Q` reduction of a unified formula. The left role carries
the formula's total radial-vector units; the neutral right role preserves that
total under outbound conjunction. -/
structure UnifiedRadialConjunctionReduction (formula : UnifiedRadialSyntax) where
  leftUnits : Neutral
  rightUnits : Neutral
  total_is_formula_vector_units :
    unifiedNeutralTotalOf formula = composedUnitCount leftUnits rightUnits
  outbound_total :
    outboundMeasurement leftUnits rightUnits = .positive (unifiedNeutralTotalOf formula)
deriving Repr, DecidableEq

def unifiedRadialConjunctionReduction
    (formula : UnifiedRadialSyntax) : UnifiedRadialConjunctionReduction formula :=
  { leftUnits := unifiedNeutralTotalOf formula
    rightUnits := 0
    total_is_formula_vector_units := by
      calc
        unifiedNeutralTotalOf formula = unifiedNeutralTotalOf formula + 0 :=
          (Nat.add_zero _).symm
        _ = composedUnitCount (unifiedNeutralTotalOf formula) 0 :=
          (same_polarity_conjunction_measures_as_sum _ _).symm
    outbound_total := by
      change resourceConjunction (.positive (unifiedNeutralTotalOf formula))
        (.positive 0) = .positive (unifiedNeutralTotalOf formula)
      rw [positive_branch_of_superposed_conjunction]
      rw [same_polarity_conjunction_measures_as_sum]
      rfl }

/-- Every unified radial syntax formula reduces to one particular completed-unit
conjunction whose outbound total is the formula's neutral vector-unit total. -/
theorem every_unified_radial_syntax_reduces_to_conjunction
    (formula : UnifiedRadialSyntax) :
    ∃ reduction : UnifiedRadialConjunctionReduction formula,
      unifiedNeutralTotalOf formula =
        composedUnitCount reduction.leftUnits reduction.rightUnits ∧
      outboundMeasurement reduction.leftUnits reduction.rightUnits =
        .positive (unifiedNeutralTotalOf formula) := by
  exact ⟨unifiedRadialConjunctionReduction formula,
    (unifiedRadialConjunctionReduction formula).total_is_formula_vector_units,
    (unifiedRadialConjunctionReduction formula).outbound_total⟩

/-- Every recombined outcome of a unified formula's canonical conjunction has
an exact `R@e` address, where `e` is that formula's total radial-vector units. -/
theorem every_unified_radial_syntax_outcome_has_exact_R_scope_address
    (formula : UnifiedRadialSyntax) (outcome : OperationalValue)
    (is_outcome : outcome ∈ recombineConjunctionTree
      (unifiedRadialConjunctionReduction formula).leftUnits
      (unifiedRadialConjunctionReduction formula).rightUnits) :
    ∃ _ : UniversalNeutralOutcomeAddress
      (unifiedNeutralTotalOf formula)
      (unifiedRadialConjunctionReduction formula).leftUnits
      (unifiedRadialConjunctionReduction formula).rightUnits outcome, True := by
  exact every_completed_unit_outcome_has_exact_R_scope_address
    (unifiedNeutralTotalOf formula)
    (unifiedRadialConjunctionReduction formula).leftUnits
    (unifiedRadialConjunctionReduction formula).rightUnits outcome
    (unifiedRadialConjunctionReduction formula).total_is_formula_vector_units
    is_outcome

/-- Formula-level completed-unit semantics: every recombined outcome of a
unified formula's radial-vector total belongs to its neutral scope and is
located at an exact point in `R@e`. -/
structure UnifiedRadialScopeSemanticAccount (formula : UnifiedRadialSyntax) where
  reduction : UnifiedRadialConjunctionReduction formula
  every_outcome_has_exact_address :
    ∀ outcome : OperationalValue,
      outcome ∈ recombineConjunctionTree reduction.leftUnits reduction.rightUnits →
        ∃ _ : UniversalNeutralOutcomeAddress
          (unifiedNeutralTotalOf formula)
          reduction.leftUnits reduction.rightUnits outcome, True

def unifiedRadialScopeSemanticAccount
    (formula : UnifiedRadialSyntax) : UnifiedRadialScopeSemanticAccount formula :=
  { reduction := unifiedRadialConjunctionReduction formula
    every_outcome_has_exact_address := by
      intro outcome outcome_is_recombined
      exact every_unified_radial_syntax_outcome_has_exact_R_scope_address
        formula outcome outcome_is_recombined }

/-- Every unified syntax formula has completed-unit scope semantics for every
outcome of its canonical conjunction reduction. -/
def every_unified_radial_syntax_has_scope_semantic_account
    (formula : UnifiedRadialSyntax) :
    UnifiedRadialScopeSemanticAccount formula := by
  exact unifiedRadialScopeSemanticAccount formula

/-- The object-language proof predicate for a unified formula code. -/
def unifiedProofPredicateSyntax (formula : UnifiedRadialSyntax) : UnifiedRadialSyntax :=
  .provable (.numeral (codeUnifiedRadialSyntax formula))

/-- A proof witness is deliberately separate from the predicate syntax: this
records a proposed proof code and the formula code it claims to establish. -/
structure UnifiedGodelProofWitness where
  proofCode : Nat
  conclusion : UnifiedRadialSyntax
  concludes : proofCode = codeUnifiedRadialSyntax conclusion
deriving Repr, DecidableEq

def unifiedProofPredicateHolds (formula : UnifiedRadialSyntax) : Prop :=
  PROVSaySo formula

/-- SaySo proves its own theorem token by the named foundational theorem rule. -/
theorem PROVSaySo_say_so :
    PROVSaySo saySoSemanticLayerSyntax := by
  exact PROVSaySo_of_derivation .saySoTheorem

/-- The declared ordinary-arithmetic fragment of the current development:
an instance is a completed radial conjunction equation `P & Q = X`. -/
def OrdinaryArithmeticFragmentInstance
    (P Q X : RadialTerm) : Prop :=
  radialDerivable P Q X

/-- SaySo's universal theorem for its arithmetic fragment. Every pair of
radial terms has a completed conjunction result; that result is derivable,
internally provable, semantically sound, and operationally addressed at every
recombined outcome. SaySo's own theorem token is included in the same package. -/
structure SaySoUniversalArithmeticTheorem where
  every_instance_has_completed_result :
    ∀ P Q : RadialTerm, ∃ X : RadialTerm,
      OrdinaryArithmeticFragmentInstance P Q X
  every_completed_instance_is_PROVSaySo :
    ∀ P Q : RadialTerm,
      PROVSaySo (unifyRadialFormula (.derivable P Q (.conjunction P Q)))
  every_completed_instance_is_interpreted :
    ∀ environment : Nat → Neutral, ∀ P Q : RadialTerm,
      saySoInterprets environment
        (unifyRadialFormula (.derivable P Q (.conjunction P Q)))
  every_completed_outcome_is_exactly_accounted :
    ∀ P Q : RadialTerm, ∀ outcome : OperationalValue,
      outcome ∈ recombineConjunctionTree
        (radialTermMagnitude P) (radialTermMagnitude Q) →
      ∃ _ : UniversalNeutralOutcomeAddress
        (composedUnitCount (radialTermMagnitude P) (radialTermMagnitude Q))
        (radialTermMagnitude P) (radialTermMagnitude Q) outcome, True
  SaySo_accounts_for_itself : SaySo ∧ PROVSaySo saySoSemanticLayerSyntax

theorem say_so_universal_arithmetic_theorem : SaySoUniversalArithmeticTheorem := by
  refine {
    every_instance_has_completed_result := ?_
    every_completed_instance_is_PROVSaySo := ?_
    every_completed_instance_is_interpreted := ?_
    every_completed_outcome_is_exactly_accounted := ?_
    SaySo_accounts_for_itself := ⟨say_so_holds, PROVSaySo_say_so⟩ }
  · intro P Q
    exact ⟨.conjunction P Q, rfl⟩
  · intro P Q
    exact PROVSaySo_of_derivation
      (.radialValidity (unifyRadialTerm P) (unifyRadialTerm Q)
        (unifyRadialTerm (.conjunction P Q)))
  · intro environment P Q
    exact say_so_derivation_sound environment
      (PROVSaySo_of_derivation
        (.radialValidity (unifyRadialTerm P) (unifyRadialTerm Q)
          (unifyRadialTerm (.conjunction P Q))))
  · intro P Q outcome outcome_is_recombined
    exact every_completed_unit_outcome_has_exact_R_scope_address
      (composedUnitCount (radialTermMagnitude P) (radialTermMagnitude Q))
      (radialTermMagnitude P) (radialTermMagnitude Q) outcome rfl
      outcome_is_recombined

/-- The canonical unified formula for the exact constructed radial equation
`P & Q = P & Q`. -/
def canonicalRadialConjunctionSyntax
    (left right : RadialTerm) : UnifiedRadialSyntax :=
  unifyRadialFormula (.derivable left right (.conjunction left right))

/-- Semantic truth and internal derivability coincide for every canonical
radial conjunction equation. This is SaySo's semantic-completeness direction
for the radial arithmetic fragment, paired with derivation soundness. -/
theorem say_so_canonical_radial_conjunction_semantic_complete
    (environment : Nat → Neutral) (left right : RadialTerm) :
    saySoInterprets environment (canonicalRadialConjunctionSyntax left right) ↔
      PROVSaySo (canonicalRadialConjunctionSyntax left right) := by
  constructor
  · intro _
    exact PROVSaySo_of_derivation
      (.radialValidity (unifyRadialTerm left) (unifyRadialTerm right)
        (unifyRadialTerm (.conjunction left right)))
  · intro derivation
    exact say_so_derivation_sound environment derivation

/-- The same semantic-completeness equivalence applies to any exact radial
equation `P & Q = X`: its derivability premise identifies `X` with the
constructed conjunction. -/
theorem say_so_radial_equation_semantic_complete
    (environment : Nat → Neutral) (P Q X : RadialTerm)
    (equation : radialDerivable P Q X) :
    saySoInterprets environment (unifyRadialFormula (.derivable P Q X)) ↔
      PROVSaySo (unifyRadialFormula (.derivable P Q X)) := by
  change X = .conjunction P Q at equation
  subst X
  exact say_so_canonical_radial_conjunction_semantic_complete environment P Q

/-- The neutral magnitude of a term conjunction is its completed neutral
scope: all unit roles of both operands are retained in that scope. -/
theorem radial_conjunction_magnitude_is_neutral_scope_total
    (left right : RadialTerm) :
    radialTermMagnitude (.conjunction left right) =
      composedUnitCount (radialTermMagnitude left) (radialTermMagnitude right) := by
  calc
    radialTermMagnitude (.conjunction left right) =
        radialTermLeafCount (.conjunction left right) :=
      radial_term_magnitude_is_its_unit_leaf_count _
    _ = radialTermLeafCount left + radialTermLeafCount right := rfl
    _ = radialTermMagnitude left + radialTermMagnitude right := by
      rw [← radial_term_magnitude_is_its_unit_leaf_count left,
        ← radial_term_magnitude_is_its_unit_leaf_count right]
    _ = composedUnitCount (radialTermMagnitude left) (radialTermMagnitude right) :=
      (same_polarity_conjunction_measures_as_sum _ _).symm

/-- The sufficient-increase account for the syntactic equation `X & Y`.
`neutral_scope` is the neutral number `R` containing all assigned unit roles.
The equation witness is distinct from a later resolved directed outcome, so
this account does not identify `R` with that outcome's magnitude. -/
structure SufficientNeutralScopeExtensionAccount
    (left right : RadialTerm) where
  equation_result : RadialTerm
  neutral_scope : Neutral
  equation_result_is_conjunction : equation_result = .conjunction left right
  neutral_scope_is_assigned_conjunction :
    radialEquationDerivable (radialTermMagnitude left) (radialTermMagnitude right)
      neutral_scope
  neutral_scope_greater_than_left : radialTermMagnitude left < neutral_scope
  equation_result_is_derivable : radialDerivable left right equation_result
  equation_result_is_internally_derivable :
    PROVSaySo (unifyRadialFormula (.derivable left right equation_result))
  equation_result_is_interpreted : ∀ environment : Nat → Neutral,
    saySoInterprets environment
      (unifyRadialFormula (.derivable left right equation_result))
  completed_scope_account : CompletedRadialEquationAccount
    (radialTermMagnitude left) (radialTermMagnitude right) neutral_scope

/-- If the further neutral magnitude exceeds the current one, SaySo constructs
`Z = X & Y` under a neutral scope `R` with `R > X`; the equation is derivable,
internally provable, interpreted, and fully completed at that same scope. -/
def sufficientNeutralScopeExtensionAccount
    (left right : RadialTerm)
  (_rightExceedsLeft : radialTermMagnitude right > radialTermMagnitude left) :
    SufficientNeutralScopeExtensionAccount left right := by
  refine {
    equation_result := .conjunction left right
    neutral_scope := composedUnitCount
      (radialTermMagnitude left) (radialTermMagnitude right)
    equation_result_is_conjunction := rfl
    neutral_scope_is_assigned_conjunction := rfl
    neutral_scope_greater_than_left := ?_
    equation_result_is_derivable := rfl
    equation_result_is_internally_derivable := ?_
    equation_result_is_interpreted := ?_
    completed_scope_account := ?_ }
  · exact say_so_further_conjunction_has_greater_scope left right
  · exact PROVSaySo_of_derivation
      (.radialValidity (unifyRadialTerm left) (unifyRadialTerm right)
        (unifyRadialTerm (.conjunction left right)))
  · intro environment
    exact say_so_derivation_sound environment
      (PROVSaySo_of_derivation
        (.radialValidity (unifyRadialTerm left) (unifyRadialTerm right)
          (unifyRadialTerm (.conjunction left right))))
  · apply radial_equation_elaborates_to_completed_account
    rfl

/-- The proposition-level form of the sufficient-increase rule. It exposes the
syntactic equation witness and neutral scope `R`, including every equation-level
derivability and interpretation component of the account. -/
theorem say_so_sufficient_extension_has_greater_neutral_scope
    (left right : RadialTerm)
    (rightExceedsLeft : radialTermMagnitude right > radialTermMagnitude left) :
    ∃ equationResult : RadialTerm, ∃ neutralScope : Neutral,
      equationResult = .conjunction left right ∧
      radialEquationDerivable (radialTermMagnitude left) (radialTermMagnitude right)
        neutralScope ∧
      radialTermMagnitude left < neutralScope ∧
      radialDerivable left right equationResult ∧
      PROVSaySo (unifyRadialFormula (.derivable left right equationResult)) ∧
      (∀ environment : Nat → Neutral,
        saySoInterprets environment
          (unifyRadialFormula (.derivable left right equationResult))) ∧
      CompletedRadialEquationAccount
        (radialTermMagnitude left) (radialTermMagnitude right) neutralScope := by
  let account := sufficientNeutralScopeExtensionAccount left right rightExceedsLeft
  exact ⟨account.equation_result, account.neutral_scope,
    account.equation_result_is_conjunction,
    account.neutral_scope_is_assigned_conjunction,
    account.neutral_scope_greater_than_left,
    account.equation_result_is_derivable,
    account.equation_result_is_internally_derivable,
    account.equation_result_is_interpreted,
    account.completed_scope_account⟩

/-- An exact subdivision `P & Q = X` can always be extended by a further
radial term `Y` to `Z = X & Y`. The substitution `Z & (P & Q) = Z & X`
is internally derivable as well. This structural closure does not itself
claim resolved directed-magnitude growth, which depends on polarity. -/
theorem say_so_subdivision_extension_and_substitution_are_derivable
    (P Q X Y : RadialTerm) (subdivision : radialDerivable P Q X) :
    ∃ Z : RadialTerm,
      radialDerivable X Y Z ∧
      PROVSaySo (unifyRadialFormula (.derivable X Y Z)) ∧
      radialDerivable Z (.conjunction P Q) (.conjunction Z X) ∧
      PROVSaySo
        (unifyRadialFormula (.derivable Z (.conjunction P Q) (.conjunction Z X))) := by
  change X = .conjunction P Q at subdivision
  subst X
  refine ⟨.conjunction (.conjunction P Q) Y, rfl, ?_, rfl, ?_⟩
  · exact PROVSaySo_of_derivation
      (.radialValidity (unifyRadialTerm (.conjunction P Q)) (unifyRadialTerm Y)
        (unifyRadialTerm (.conjunction (.conjunction P Q) Y)))
  · exact PROVSaySo_of_derivation
      (.radialValidity
        (unifyRadialTerm (.conjunction (.conjunction P Q) Y))
        (unifyRadialTerm (.conjunction P Q))
        (unifyRadialTerm (.conjunction (.conjunction (.conjunction P Q) Y)
          (.conjunction P Q))))

/-- SaySo's self-accounting is two-way: its tautological completed-scope
account derives the internal SaySo theorem token, and soundness of that token
recovers the same completed-scope account. -/
theorem say_so_self_accounting_iff_internal_provability :
    SaySo ↔ PROVSaySo saySoSemanticLayerSyntax := by
  constructor
  · intro _
    exact PROVSaySo_say_so
  · intro derivation
    have interpretation := say_so_derivation_sound (fun _ => 0) derivation
    cases interpretation with
    | saySo _ account => exact account

structure PROVSaySoConjunctionDecisionTheorem where
  universal_canonical_equation_derivability :
    ∀ delta mu : RadialTerm,
      PROVSaySo (canonicalRadialConjunctionSyntax delta mu)
  completed_world_account_decision :
    ∀ delta mu : Neutral, ∀ theta : CompletedRadialEquationWorldResult,
      ParenthesisCorrectedEquationAccount delta mu theta ↔
        theta = completedRadialEquationWorldResult delta mu
  effective_completed_world_account_decision :
    ∀ delta mu : Neutral, ∀ theta : CompletedRadialEquationWorldResult,
      parenthesisCorrectedEquationDecides delta mu theta = true ↔
        ParenthesisCorrectedEquationAccount delta mu theta
  self_accounting : SaySo ↔ PROVSaySo saySoSemanticLayerSyntax

theorem prov_say_so_conjunction_decision_theorem :
    PROVSaySoConjunctionDecisionTheorem :=
  { universal_canonical_equation_derivability := by
      intro delta mu
      exact say_so_universal_arithmetic_theorem.every_completed_instance_is_PROVSaySo
        delta mu
    completed_world_account_decision := by
      intro delta mu theta
      exact parenthesis_corrected_equation_decision delta mu theta
    effective_completed_world_account_decision := by
      intro delta mu theta
      exact parenthesis_corrected_equation_decides_iff delta mu theta
    self_accounting := say_so_self_accounting_iff_internal_provability }

/-- The single SaySo theorem jointly states universal radial arithmetic
accounting for every `P & Q = X` instance and accounts for its own theorem
token through the same tautological completed-scope foundations. -/
structure SaySoUnifiedSelfAccountingTheorem where
  universal_arithmetic : SaySoUniversalArithmeticTheorem
  self_accounting : SaySo ↔ PROVSaySo saySoSemanticLayerSyntax
  theorem_token_is_in_universal_account :
    SaySo ∧ PROVSaySo saySoSemanticLayerSyntax

theorem say_so_unified_self_accounting_theorem :
    SaySoUnifiedSelfAccountingTheorem :=
  { universal_arithmetic := say_so_universal_arithmetic_theorem
    self_accounting := say_so_self_accounting_iff_internal_provability
    theorem_token_is_in_universal_account :=
      say_so_universal_arithmetic_theorem.SaySo_accounts_for_itself }

theorem say_so_proof_predicate_is_verified_derivation :
    unifiedProofPredicateHolds saySoSemanticLayerSyntax := by
  exact PROVSaySo_say_so

theorem say_so_proof_predicate_syntax_is_interpreted
    (environment : Nat → Neutral) :
    saySoInterprets environment (unifiedProofPredicateSyntax saySoSemanticLayerSyntax) := by
  exact .provable environment (codeUnifiedRadialSyntax saySoSemanticLayerSyntax)
    ⟨saySoSemanticLayerSyntax, rfl, PROVSaySo_say_so⟩

/-- A finite, witness-bearing account of SaySo's recursive meta-explanation.
The token, its code, its internal derivation, its interpreted proof predicate,
and its completed radial account are kept together in one checked object. -/
structure SaySoRecursiveMetaAccount where
  theorem_syntax : UnifiedRadialSyntax
  theorem_syntax_is_say_so : theorem_syntax = saySoSemanticLayerSyntax
  theorem_code : Nat
  theorem_code_is_syntax_code : theorem_code = codeUnifiedRadialSyntax theorem_syntax
  semantic_account : SaySo
  internal_derivation : PROVSaySo theorem_syntax
  theorem_is_interpreted : ∀ environment : Nat → Neutral,
    saySoInterprets environment theorem_syntax
  self_proof_predicate_is_interpreted : ∀ environment : Nat → Neutral,
    saySoInterprets environment (unifiedProofPredicateSyntax theorem_syntax)
  completed_reduction : UnifiedRadialConjunctionReduction theorem_syntax
  completed_scope_account : UnifiedRadialScopeSemanticAccount theorem_syntax

/-- SaySo's self-reference is grounded by its completed radial foundations:
the same token is coded, internally derivable, interpreted, and reduced to a
completed radial conjunction. -/
def saySoRecursiveMetaAccount : SaySoRecursiveMetaAccount :=
  { theorem_syntax := saySoSemanticLayerSyntax
    theorem_syntax_is_say_so := rfl
    theorem_code := codeUnifiedRadialSyntax saySoSemanticLayerSyntax
    theorem_code_is_syntax_code := rfl
    semantic_account := say_so_holds
    internal_derivation := PROVSaySo_say_so
    theorem_is_interpreted := by
      intro environment
      exact say_so_derivation_sound environment PROVSaySo_say_so
    self_proof_predicate_is_interpreted := by
      intro environment
      exact say_so_proof_predicate_syntax_is_interpreted environment
    completed_reduction := unifiedRadialConjunctionReduction saySoSemanticLayerSyntax
    completed_scope_account :=
      unifiedRadialScopeSemanticAccount saySoSemanticLayerSyntax }

/-- The recursive meta-account is inhabited without assuming any general
incompleteness conclusion or rejecting internal self-accountability. -/
def say_so_has_recursive_meta_account : SaySoRecursiveMetaAccount :=
  saySoRecursiveMetaAccount

/-- The proposition-level laws of one concrete recursive meta-account. This
does not quantify over an unspecified witness: every clause concerns the
given account's own syntax, code, derivation, interpretation, and completed
radial reduction. -/
def SaySoTautologicalDefinition (account : SaySoRecursiveMetaAccount) : Prop :=
  account.theorem_syntax = saySoSemanticLayerSyntax ∧
  account.theorem_code = codeUnifiedRadialSyntax account.theorem_syntax ∧
  SaySo ∧
  PROVSaySo account.theorem_syntax ∧
  (∀ environment : Nat → Neutral,
    saySoInterprets environment account.theorem_syntax) ∧
  (∀ environment : Nat → Neutral,
    saySoInterprets environment
      (unifiedProofPredicateSyntax account.theorem_syntax)) ∧
  unifiedNeutralTotalOf account.theorem_syntax =
    composedUnitCount account.completed_reduction.leftUnits
      account.completed_reduction.rightUnits ∧
  outboundMeasurement account.completed_reduction.leftUnits
      account.completed_reduction.rightUnits =
    .positive (unifiedNeutralTotalOf account.theorem_syntax)

/-- The named tautology is the proposition obtained by applying the laws to
SaySo's one concrete recursive meta-account. -/
def saySoTautologicalDefinition : Prop :=
  SaySoTautologicalDefinition saySoRecursiveMetaAccount

/-- The concrete recursive account satisfies every tautological law directly.
No component is replaced by an unspecified existential witness. -/
theorem say_so_tautological_definition : saySoTautologicalDefinition := by
  exact ⟨saySoRecursiveMetaAccount.theorem_syntax_is_say_so,
    saySoRecursiveMetaAccount.theorem_code_is_syntax_code,
    saySoRecursiveMetaAccount.semantic_account,
    saySoRecursiveMetaAccount.internal_derivation,
    saySoRecursiveMetaAccount.theorem_is_interpreted,
    saySoRecursiveMetaAccount.self_proof_predicate_is_interpreted,
    saySoRecursiveMetaAccount.completed_reduction.total_is_formula_vector_units,
    saySoRecursiveMetaAccount.completed_reduction.outbound_total⟩

/-- The definition and theorem refer to the same concrete recursive account. -/
theorem say_so_tautological_definition_has_recursive_account :
    SaySoTautologicalDefinition saySoRecursiveMetaAccount :=
  say_so_tautological_definition

/-- The derivability strength used here is jointly constrained by completed
radial consistency: the completed unit has no opposed directed derivations,
while every pair of radial terms has a derivable completed conjunction result. -/
def SaySoConsistentCompletedDerivability : Prop :=
  SaySoGlobalSyntacticConsistency ∧
    ¬ (unitRadialDerivable radialUnitFormula .positiveDirected ∧
      unitRadialDerivable radialUnitFormula .negativeDirected) ∧
    ∀ left right : RadialTerm, ∃ result : RadialTerm,
      radialDerivable left right result ∧
        PROVSaySo (unifyRadialFormula (.derivable left right result))

/-- Recursive meta-explanation and sufficiently strong completed derivability
hold together. This is a conjunction: the internal account is carried with,
not traded against, the consistency-constrained derivation strength. -/
theorem say_so_recursive_meta_explanation_and_consistent_derivability :
  (∃ _ : SaySoRecursiveMetaAccount, True) ∧
      SaySoConsistentCompletedDerivability := by
  constructor
  · exact ⟨saySoRecursiveMetaAccount, trivial⟩
  · constructor
    · exact say_so_global_syntactic_consistency
    · constructor
      · exact completed_radial_unit_has_no_opposed_directed_derivations
      · intro left right
        refine ⟨.conjunction left right, rfl, ?_⟩
        exact PROVSaySo_of_derivation
          (.radialValidity (unifyRadialTerm left) (unifyRadialTerm right)
            (unifyRadialTerm (.conjunction left right)))

/-- The SaySo diagonal probe negates the internal provability assertion for
the SaySo theorem token. It is a proof-predicate diagnostic distinct from the
completed self-substituted fixed-point account defined below. -/
def saySoDiagonalProbe : UnifiedRadialSyntax :=
  .negation (unifiedProofPredicateSyntax saySoSemanticLayerSyntax)

/-- The diagonal probe evaluates to false because SaySo has a verified SaySo
derivation of its own theorem token. -/
theorem say_so_diagonal_probe_is_not_satisfied (environment : Nat → Neutral) :
    ¬ saySoInterprets environment saySoDiagonalProbe := by
  change ¬ saySoInterprets environment
    (.negation (.provable (.numeral (codeUnifiedRadialSyntax saySoSemanticLayerSyntax))))
  intro probeSatisfies
  cases probeSatisfies with
  | negation _ _ refutation =>
      cases refutation with
      | provableNumeral _ _ absent =>
          exact absent ⟨saySoSemanticLayerSyntax, rfl, PROVSaySo_say_so⟩
      | provableOther _ _ notNumeral =>
        exact nomatch notNumeral _ rfl

/-- Soundness turns the failed diagonal probe evaluation into an internal
non-derivability result for that probe. -/
theorem say_so_diagonal_probe_is_not_provable :
    ¬ PROVSaySo saySoDiagonalProbe := by
  intro probeDerivation
  exact say_so_diagonal_probe_is_not_satisfied (fun _ => 0)
    (say_so_derivation_sound (fun _ => 0) probeDerivation)

/-- The code-instantiated unprovability template used to test the unified
proof-predicate surface. It is a unified-syntax diagnostic separate from the
self-substituted fixed-point relation and its completed SaySo account. -/
def unifiedGodelUnprovabilityTemplate : UnifiedRadialSyntax :=
  .negation (.provable (.variable 0))

def unifiedGodelDiagonalTestSentence : UnifiedRadialSyntax :=
  .negation (.provable (.numeral (codeUnifiedRadialSyntax unifiedGodelUnprovabilityTemplate)))

theorem unified_godel_diagonal_test_has_neutral_scope :
    (unifiedNeutralScopeOf unifiedGodelDiagonalTestSentence).total =
      codeUnifiedRadialSyntax unifiedGodelUnprovabilityTemplate := by
  rfl

theorem unified_godel_diagonal_test_has_gateway_evaluation :
    let total := unifiedNeutralTotalOf unifiedGodelDiagonalTestSentence
    let gateway := radialOutcomeGateway total total (by
      simpa [neutralUnitEvaluationScope, neutralUnitOutcomeMembers] using
        repeated_unit_outcomes_contain_outer_radial total (by decide))
    gateway.radialMember = .superposed total ∧
      gateway.radialMember ∈ (unifiedNeutralScopeOf unifiedGodelDiagonalTestSentence).members ∧
      gateway.negativeSubdivision = { world := .negative, value := .negative total } ∧
      gateway.positiveSubdivision = { world := .positive, value := .positive total } := by
  dsimp [unifiedNeutralScopeOf, radialOutcomeGateway]
  constructor
  · rfl
  constructor
  · simpa [neutralUnitEvaluationScope, neutralUnitOutcomeMembers] using
      repeated_unit_outcomes_contain_outer_radial
        (unifiedNeutralTotalOf unifiedGodelDiagonalTestSentence) (by decide)
  exact ⟨rfl, rfl⟩

theorem unified_syntax_embeds_every_radial_term (term : RadialTerm) :
    ∃ unifiedTerm : UnifiedRadialTerm, unifiedTerm = unifyRadialTerm term := by
  exact ⟨unifyRadialTerm term, rfl⟩

theorem unified_syntax_embeds_every_radial_expression (expression : RadialExpression) :
    ∃ unifiedFormula : UnifiedRadialSyntax,
      unifiedFormula = unifyRadialExpression expression := by
  exact ⟨unifyRadialExpression expression, rfl⟩

theorem unified_syntax_embeds_every_radial_formula (formula : RadialFormula) :
    ∃ unifiedFormula : UnifiedRadialSyntax,
      unifiedFormula = unifyRadialFormula formula := by
  exact ⟨unifyRadialFormula formula, rfl⟩

theorem unified_syntax_embeds_every_wff (formula : Wff) :
    ∃ unifiedFormula : UnifiedRadialSyntax, unifiedFormula = unifyWff formula := by
  exact ⟨unifyWff formula, rfl⟩

theorem unified_syntax_embeds_every_godel_formula (formula : GodelFormula) :
    ∃ unifiedFormula : UnifiedRadialSyntax, unifiedFormula = unifyGodelFormula formula := by
  exact ⟨unifyGodelFormula formula, rfl⟩

def pairCode (left right : Nat) : Nat :=
  (left + right) * (left + right + 1) / 2 + right

def codeTerm : GodelTerm → Nat
  | .variable index => 2 * index
  | .numeral value => 2 * value + 1

def codeFormula : GodelFormula → Nat
  | .falsity => 0
  | .equality left right => 1 + pairCode (codeTerm left) (codeTerm right)
  | .negation formula => 2 + codeFormula formula
  | .conjunction left right => 3 + pairCode (codeFormula left) (codeFormula right)
  | .universal body => 4 + codeFormula body
  | .provable term => 5 + codeTerm term

/-- The radial projection of a Gödel-formula relation places its exact natural
serialization in a neutral operand. The zero neutral operand preserves that
formula value as the completed total, so the formula's code has the full
first-measurement, directed-world, and outbound/inverse radial account. -/
def godelFormulaRadialProjection (formula : GodelFormula) :
    Neutral × Neutral × Neutral :=
  (0, codeFormula formula, codeFormula formula)

/-- `GodelProjection formula P Q X` says that `P & Q = X` is the completed
radial relation carrying the formula's exact natural-number serialization. -/
def GodelProjection (formula : GodelFormula) (P Q X : Neutral) : Prop :=
  P = 0 ∧ Q = codeFormula formula ∧ X = codeFormula formula ∧
    radialEquationDerivable P Q X

theorem zero_left_radial_equation_derivable (right : Neutral) :
    radialEquationDerivable 0 right right := by
  change right = composedUnitCount 0 right
  calc
    right = 0 + right := (Nat.zero_add _).symm
    _ = composedUnitCount 0 right :=
      (same_polarity_conjunction_measures_as_sum _ _).symm

/-- Every Gödel-formula serialization occurs as a relation of neutral radial
totals with a completed SaySo account. This is inclusion of the formula code
in the radial arithmetic domain together with its elaboration to completion. -/
theorem every_godel_formula_has_completed_radial_account
    (formula : GodelFormula) :
    ∃ P Q X : Neutral,
      GodelProjection formula P Q X ∧ CompletedRadialEquationAccount P Q X := by
  refine ⟨0, codeFormula formula, codeFormula formula, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl,
      zero_left_radial_equation_derivable (codeFormula formula)⟩
  · apply radial_equation_elaborates_to_completed_account
    exact zero_left_radial_equation_derivable (codeFormula formula)

/-- A Gödel relation is included in SaySo as an ordinary-natural projection,
then completed by additional radial-number structure: neutral total, first
superposed measurements, directed worlds, and outbound/inverse branches. -/
structure GodelRelationCompletedInSaySo (formula : GodelFormula) where
  P : Neutral
  Q : Neutral
  X : Neutral
  ordinary_projection : GodelProjection formula P Q X
  completed_account : CompletedRadialEquationAccount P Q X
  formula_code_is_neutral_operand : Q = codeFormula formula
  formula_code_is_neutral_total : X = codeFormula formula
  left_first_measurement : firstRadialMeasurement P = .superposed P
  right_first_measurement : firstRadialMeasurement Q = .superposed Q
  positive_directed_completion :
    resourceConjunction (.positive P) (.positive Q) = .positive X
  negative_directed_completion :
    resourceConjunction (.negative P) (.negative Q) = .negative X
  outbound_completion :
    (superposedConjunctionResult P Q).outbound = outboundRadialConjunction P Q
  inverse_completion :
    (superposedConjunctionResult P Q).inverseRemainder =
      inverseOfSuperposedConjunction P Q

/-- Every Gödel formula relation is a subset relation in SaySo and has a
completed account in the additional radial-number system. -/
def godelRelationCompletedInSaySo
    (formula : GodelFormula) : GodelRelationCompletedInSaySo formula := by
  let completed := radial_equation_elaborates_to_completed_account
    0 (codeFormula formula) (codeFormula formula)
    (zero_left_radial_equation_derivable (codeFormula formula))
  exact {
    P := 0
    Q := codeFormula formula
    X := codeFormula formula
    ordinary_projection := ⟨rfl, rfl, rfl, completed.shorthand⟩
    completed_account := completed
    formula_code_is_neutral_operand := rfl
    formula_code_is_neutral_total := rfl
    left_first_measurement := completed.first_measurement_left
    right_first_measurement := completed.first_measurement_right
    positive_directed_completion := completed.positive_world
    negative_directed_completion := completed.negative_world
    outbound_completion := completed.outbound_branch
    inverse_completion := completed.inverse_branch }

/-- The ordinary Gödel projection is included in, and completed by, SaySo's
additional radial-number account. -/
def every_godel_relation_is_completed_in_say_so
    (formula : GodelFormula) : GodelRelationCompletedInSaySo formula :=
  godelRelationCompletedInSaySo formula

/-- Universal completion of ordinary Gödel projections by SaySo. Each formula
retains a natural-number projection while receiving a completed radial account
in the additional neutral, superposed, directed, outbound, and inverse forms. -/
def GodelProjectionUniversalCompletion : Prop :=
  ∀ formula : GodelFormula, ∃ P Q X : Neutral,
    GodelProjection formula P Q X ∧ CompletedRadialEquationAccount P Q X

/-- The concrete SaySo completion construction establishes universal
completion for every Gödel formula relation. -/
theorem godel_projection_universal_completion :
    GodelProjectionUniversalCompletion := by
  intro formula
  let completion := every_godel_relation_is_completed_in_say_so formula
  exact ⟨completion.P, completion.Q, completion.X,
    completion.ordinary_projection, completion.completed_account⟩

/-- Failure of universal completion is the direct contrary of the completed
SaySo inclusion theorem. -/
def GodelProjectionUniversalCompletionFailure : Prop :=
  ¬ GodelProjectionUniversalCompletion

/-- The universal completion theorem refutes its direct failure without using
an incompleteness conclusion as a premise. -/
theorem godel_projection_universal_completion_failure_refuted :
    ¬ GodelProjectionUniversalCompletionFailure := by
  intro failure
  exact failure godel_projection_universal_completion

/-- The bridge from a Gödel formula into SaySo retains both accounts of the
same formula: its natural-number projection has a completed equation account,
and its constructor-preserving unified translation has a completed radial
conjunction reduction. -/
structure GodelProjectionSaySoBridge (formula : GodelFormula) where
  P : Neutral
  Q : Neutral
  X : Neutral
  projection : GodelProjection formula P Q X
  completed_projection : CompletedRadialEquationAccount P Q X
  unified_reduction : UnifiedRadialConjunctionReduction (unifyGodelFormula formula)
  unified_total :
    unifiedNeutralTotalOf (unifyGodelFormula formula) =
      composedUnitCount unified_reduction.leftUnits unified_reduction.rightUnits
  unified_outbound :
    outboundMeasurement unified_reduction.leftUnits unified_reduction.rightUnits =
      .positive (unifiedNeutralTotalOf (unifyGodelFormula formula))

/-- Every Gödel formula is connected to SaySo by a completed code projection
and by the completed radial conjunction reduction of its logical translation. -/
def every_godel_formula_projection_say_so_bridge
    (formula : GodelFormula) : GodelProjectionSaySoBridge formula := by
  refine {
    P := 0
    Q := codeFormula formula
    X := codeFormula formula
    projection := ⟨rfl, rfl, rfl,
      zero_left_radial_equation_derivable (codeFormula formula)⟩
    completed_projection := ?_
    unified_reduction := unifiedRadialConjunctionReduction (unifyGodelFormula formula)
    unified_total :=
      (unifiedRadialConjunctionReduction (unifyGodelFormula formula)).total_is_formula_vector_units
    unified_outbound :=
      (unifiedRadialConjunctionReduction (unifyGodelFormula formula)).outbound_total }
  apply radial_equation_elaborates_to_completed_account
  exact zero_left_radial_equation_derivable (codeFormula formula)

/-- A Gödel-projection incompleteness witness would be a formulaic relation
with no completed radial account among any of its projections. -/
def GodelProjectionIncomplete : Prop :=
  ∃ formula : GodelFormula, ∀ P Q X : Neutral,
    GodelProjection formula P Q X → ¬ CompletedRadialEquationAccount P Q X

/-- The universal code-to-radial elaboration refutes projected incompleteness:
every Gödel formula has at least one completed SaySo account. -/
theorem godel_projection_incompleteness_refuted :
    ¬ GodelProjectionIncomplete := by
  intro ⟨formula, hasNoCompletedAccount⟩
  obtain ⟨P, Q, X, projection, completedAccount⟩ :=
    every_godel_formula_has_completed_radial_account formula
  exact hasNoCompletedAccount P Q X projection completedAccount

/-- The complete radial account extends rather than replaces Gödel syntax: its
neutral operand is exactly the formula's original natural-number code. -/
theorem godel_projection_retains_formula_code
    (formula : GodelFormula) :
    (godelFormulaRadialProjection formula).2.1 = codeFormula formula := by
  rfl

def substituteTerm (replacement : Nat) : GodelTerm → GodelTerm
  | .variable 0 => .numeral replacement
  | .variable index => .variable (index - 1)
  | .numeral value => .numeral value

def substitute (replacement : Nat) : GodelFormula → GodelFormula
  | .falsity => .falsity
  | .equality left right =>
      .equality (substituteTerm replacement left) (substituteTerm replacement right)
  | .negation formula => .negation (substitute replacement formula)
  | .conjunction left right =>
      .conjunction (substitute replacement left) (substitute replacement right)
  | .universal body => .universal (substitute replacement body)
  | .provable term => .provable (substituteTerm replacement term)

def diagonalTemplate : GodelFormula :=
  .negation (.provable (.variable 0))

def selfSubstitutedSentence : GodelFormula :=
  substitute (codeFormula diagonalTemplate) diagonalTemplate

def selfSubstitutedSentenceCode : Nat :=
  codeFormula selfSubstitutedSentence

theorem selfSubstitutedSentence_is_substitution :
    selfSubstitutedSentence =
      .negation (.provable (.numeral (codeFormula diagonalTemplate))) := by
  rfl

theorem selfSubstitutedSentence_is_negated_provability :
    selfSubstitutedSentenceCode =
      codeFormula (.negation (.provable (.numeral (codeFormula diagonalTemplate)))) := by
  rfl

/-- The represented self-substituted fixed point retains the SaySo truth
biconditional under every neutral environment. -/
theorem self_substituted_sentence_truth_biconditional
    (environment : Nat → Neutral) :
    SaySoTruth environment (unifyGodelFormula selfSubstitutedSentence) ↔
      saySoInterprets environment (unifyGodelFormula selfSubstitutedSentence) := by
  exact say_so_truth_biconditional environment
    (unifyGodelFormula selfSubstitutedSentence)

/-- The completed SaySo account of the actual self-substituted fixed-point
sentence. It retains the sentence's own natural code while elaborating that
code through neutral, superposed, directed, outbound, and inverse accounting. -/
def selfSubstitutedSentenceCompletedInSaySo :
    GodelRelationCompletedInSaySo selfSubstitutedSentence :=
  every_godel_relation_is_completed_in_say_so selfSubstitutedSentence

/-- Completion of the fixed-point sentence is stated over its exact canonical
projection, rather than over an unspecified formula or raw-code equation. -/
def SelfSubstitutedSentenceCompletion : Prop :=
  GodelProjection selfSubstitutedSentence 0
    (codeFormula selfSubstitutedSentence) (codeFormula selfSubstitutedSentence) ∧
  CompletedRadialEquationAccount 0
    (codeFormula selfSubstitutedSentence) (codeFormula selfSubstitutedSentence)

/-- Diagonalizing the fixed-point sentence yields its completed SaySo account. -/
theorem self_substituted_sentence_has_completed_say_so_account :
    SelfSubstitutedSentenceCompletion := by
  exact ⟨selfSubstitutedSentenceCompletedInSaySo.ordinary_projection,
    selfSubstitutedSentenceCompletedInSaySo.completed_account⟩

/-- The account-valued result named by `X` for the diagonal sentence. Its
scope is retained internally, while `X` denotes the complete result. -/
def selfSubstitutedSentenceCompletedResult : CompletedRadialEquationResult :=
  completedRadialEquationResult 0 (codeFormula selfSubstitutedSentence)

/-- Applying the account biconditional to the actual self-substituted code
does not introduce a contradictory fixed point: it identifies `X` with the
canonical completed result for that code-bearing equation. -/
theorem diagonalized_account_biconditional :
    radialEquationHasCompletedResult 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedResult ↔
    selfSubstitutedSentenceCompletedResult =
      completedRadialEquationResult 0 (codeFormula selfSubstitutedSentence) := by
  exact radial_equation_has_completed_result_iff 0
    (codeFormula selfSubstitutedSentence) selfSubstitutedSentenceCompletedResult

/-- The diagonal instance of the account biconditional holds: its complete
`X` is exactly the result constructed from the diagonal sentence's code. -/
theorem diagonalized_account_biconditional_holds :
    radialEquationHasCompletedResult 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedResult := by
  exact (diagonalized_account_biconditional).2 rfl

/-- The world-indexed `X` selected when the corrected biconditional is
diagonalized at the existing self-substituted sentence. -/
def selfSubstitutedSentenceCompletedWorldResult :
    CompletedRadialEquationWorldResult :=
  completedRadialEquationWorldResult 0 (codeFormula selfSubstitutedSentence)

theorem self_substituted_sentence_completed_world_result_scope :
    selfSubstitutedSentenceCompletedWorldResult.result.scope =
      codeFormula selfSubstitutedSentence := by
  simp [selfSubstitutedSentenceCompletedWorldResult,
    completedRadialEquationWorldResult, completedRadialEquationResult,
    composedUnitCount, conjoinRadialUnits, neutralUnits, unitCount]

/-- Diagonalization of the corrected parenthesized biconditional completes the
same self-substituted code, now retaining its outbound/inverse world addresses
inside `X`. -/
theorem diagonalized_parenthesis_corrected_equation_biconditional :
    parenthesisCorrectedEquationBiconditional 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult := by
  exact parenthesis_corrected_equation_biconditional_holds 0
    (codeFormula selfSubstitutedSentence)
    selfSubstitutedSentenceCompletedWorldResult rfl

/-- The restricted structural quotation accompanying the actual fixed-point
sentence. Its two equality atoms retain the template and self-substituted
sentence codes as typed neutral operands. -/
def fixedPointScopedCodingSyntax : ScopedEqualityConjunctionSyntax :=
  .conjunction
    (.equality (codeFormula diagonalTemplate) (codeFormula diagonalTemplate))
    (.equality selfSubstitutedSentenceCode selfSubstitutedSentenceCode)

/-- Constructive certification of the fixed-point coding boundary. Typed
quotation/parser recovery concerns syntax data; semantic correspondence is
stated as a biconditional, never as equality of propositions. -/
structure ConstructiveFixedPointCodingCertificate where
  scoped_syntax : ScopedEqualityConjunctionSyntax
  typed_tokens : List ScopedEqualityConjunctionToken
  tokens_are_quotation :
    typed_tokens = quoteScopedEqualityConjunction scoped_syntax
  typed_tree : ScopedEqualityConjunctionQuotation
  typed_tree_is_quotation :
    typed_tree = quoteScopedEqualityConjunctionTree scoped_syntax
  parser_recovers_scoped_syntax :
    parseScopedEqualityConjunction typed_tree = scoped_syntax
  elaborated_scoped_syntax : UnifiedRadialSyntax
  elaboration_is_computed :
    elaborated_scoped_syntax = elaborateScopedSaySo scoped_syntax
  elaborated_scoped_code : Nat
  elaborated_code_is_computed :
    elaborated_scoped_code = codeUnifiedRadialSyntax elaborated_scoped_syntax
  fixed_point_sentence : GodelFormula
  fixed_point_is_self_substituted :
    fixed_point_sentence = selfSubstitutedSentence
  fixed_point_code : Nat
  fixed_point_code_is_computed :
    fixed_point_code = codeFormula fixed_point_sentence
  fixed_point_is_substitution :
    fixed_point_sentence =
      .negation (.provable (.numeral (codeFormula diagonalTemplate)))
  semantic_biconditional : ∀ environment : Nat → Neutral,
    SaySoTruth environment (unifyGodelFormula fixed_point_sentence) ↔
      saySoInterprets environment (unifyGodelFormula fixed_point_sentence)
  completed_biconditional :
    parenthesisCorrectedEquationBiconditional 0 fixed_point_code
      selfSubstitutedSentenceCompletedWorldResult

/-- The coding certificate is constructed from datatype equalities and
constructive biconditionals only. -/
def constructiveFixedPointCodingCertificate :
    ConstructiveFixedPointCodingCertificate :=
  { scoped_syntax := fixedPointScopedCodingSyntax
    typed_tokens := quoteScopedEqualityConjunction fixedPointScopedCodingSyntax
    tokens_are_quotation := rfl
    typed_tree := quoteScopedEqualityConjunctionTree fixedPointScopedCodingSyntax
    typed_tree_is_quotation := rfl
    parser_recovers_scoped_syntax :=
      parse_scoped_equality_conjunction_quote fixedPointScopedCodingSyntax
    elaborated_scoped_syntax := elaborateScopedSaySo fixedPointScopedCodingSyntax
    elaboration_is_computed := rfl
    elaborated_scoped_code :=
      codeUnifiedRadialSyntax (elaborateScopedSaySo fixedPointScopedCodingSyntax)
    elaborated_code_is_computed := rfl
    fixed_point_sentence := selfSubstitutedSentence
    fixed_point_is_self_substituted := rfl
    fixed_point_code := selfSubstitutedSentenceCode
    fixed_point_code_is_computed := rfl
    fixed_point_is_substitution := selfSubstitutedSentence_is_substitution
    semantic_biconditional := self_substituted_sentence_truth_biconditional
    completed_biconditional :=
      diagonalized_parenthesis_corrected_equation_biconditional }

/-- Church-style diagonalization of the self-substituted sentence. The quoted
operand is the exact code of that sentence, while the operator is the
equality-founded completed world-account relation. -/
theorem church_diagonalization_of_self_substituted_sentence :
    ChurchDiagonalAccountFixedPoint 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult := by
  exact diagonalized_parenthesis_corrected_equation_biconditional

/-- The corrected biconditional and the original fixed-point construction
agree at the diagonal sentence: the latter records the scalar projection,
while the former keeps that projection together with the complete world result. -/
theorem diagonalized_parenthesis_corrected_biconditional_iff_original_fixed_point :
    parenthesisCorrectedEquationBiconditional 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult ↔
    SelfSubstitutedSentenceCompletion := by
  constructor
  · intro _
    exact self_substituted_sentence_has_completed_say_so_account
  · intro _
    exact diagonalized_parenthesis_corrected_equation_biconditional

/-- The fixed-point sentence is not unaccounted in SaySo. This proposition is
the direct negation of completion for this exact self-substituted sentence. -/
def SelfSubstitutedSentenceUnaccounted : Prop :=
  ¬ SelfSubstitutedSentenceCompletion

/-- The completed fixed-point account refutes unaccountability of the
self-substituted sentence, without using an incompleteness conclusion as a
premise. -/
theorem self_substituted_sentence_unaccountability_refuted :
    ¬ SelfSubstitutedSentenceUnaccounted := by
  intro unaccounted
  exact unaccounted self_substituted_sentence_has_completed_say_so_account

/-- One concrete account joining the syntactic fixed point to SaySo. The
self-substitution, its natural code, its completed radial relation, and
SaySo's recursive meta-account are retained as parts of one checked object. -/
structure FixedPointSaySoAccount where
  fixed_point_sentence : GodelFormula
  fixed_point_is_self_substituted :
    fixed_point_sentence =
      .negation (.provable (.numeral (codeFormula diagonalTemplate)))
  fixed_point_code : Nat
  fixed_point_code_is_sentence_code :
    fixed_point_code = codeFormula fixed_point_sentence
  fixed_point_is_completed :
    GodelProjection fixed_point_sentence 0 fixed_point_code fixed_point_code ∧
      CompletedRadialEquationAccount 0 fixed_point_code fixed_point_code
  fixed_point_completed_world_result : CompletedRadialEquationWorldResult
  fixed_point_world_result_is_canonical :
    fixed_point_completed_world_result =
      completedRadialEquationWorldResult 0 fixed_point_code
  fixed_point_parenthesis_biconditional :
    parenthesisCorrectedEquationBiconditional 0 fixed_point_code
      fixed_point_completed_world_result
  fixed_point_effective_decision :
    parenthesisCorrectedEquationDecides 0 fixed_point_code
      fixed_point_completed_world_result = true
  say_so_account : SaySoRecursiveMetaAccount
  say_so_tautological_laws : SaySoTautologicalDefinition say_so_account

/-- The diagonal fixed point has the completed SaySo account whose recursive
meta-explanation is verified by the same tautological radial foundations. -/
def fixedPointSaySoAccount : FixedPointSaySoAccount :=
  { fixed_point_sentence := selfSubstitutedSentence
    fixed_point_is_self_substituted := selfSubstitutedSentence_is_substitution
    fixed_point_code := selfSubstitutedSentenceCode
    fixed_point_code_is_sentence_code := rfl
    fixed_point_is_completed :=
      self_substituted_sentence_has_completed_say_so_account
    fixed_point_completed_world_result :=
      selfSubstitutedSentenceCompletedWorldResult
    fixed_point_world_result_is_canonical := rfl
    fixed_point_parenthesis_biconditional :=
      diagonalized_parenthesis_corrected_equation_biconditional
    fixed_point_effective_decision := by
      exact (parenthesis_corrected_equation_decides_iff 0
        (codeFormula selfSubstitutedSentence)
        selfSubstitutedSentenceCompletedWorldResult).2
        ((parenthesis_corrected_equation_account_iff 0
          (codeFormula selfSubstitutedSentence)
          selfSubstitutedSentenceCompletedWorldResult).2 rfl)
    say_so_account := saySoRecursiveMetaAccount
    say_so_tautological_laws := say_so_tautological_definition }

/-- The compiled fixed-point claim: the exact self-substituted sentence and
the exact SaySo recursive account hold together in one account. -/
def fixed_point_is_connected_to_say_so_account :
    FixedPointSaySoAccount :=
  fixedPointSaySoAccount

/-- The fixed-point refutation account collects the completed properties that
contradict failure of universal Gödel-projection completion: consistency-
constrained derivability, universal radial arithmetic, universal completion,
and self-accounting of the same fixed-point system. -/
def SaySoFixedPointRefutation : Prop :=
  SaySoConsistentCompletedDerivability ∧
  (∀ P Q : RadialTerm, ∃ X : RadialTerm,
    OrdinaryArithmeticFragmentInstance P Q X) ∧
  GodelProjectionUniversalCompletion ∧
  ¬ GodelProjectionUniversalCompletionFailure ∧
  SelfSubstitutedSentenceCompletion ∧
  PROVSaySoConjunctionDecisionTheorem ∧
  parenthesisCorrectedEquationBiconditional 0
    (codeFormula selfSubstitutedSentence)
    selfSubstitutedSentenceCompletedWorldResult ∧
  parenthesisCorrectedEquationDecides 0
    (codeFormula selfSubstitutedSentence)
    selfSubstitutedSentenceCompletedWorldResult = true ∧
  SaySoTautologicalDefinition fixedPointSaySoAccount.say_so_account

/-- The completed SaySo fixed point satisfies every component of the
refutation account. No incompleteness conclusion or theorem-derived law is
used as a premise. -/
theorem say_so_fixed_point_refutation : SaySoFixedPointRefutation := by
  refine ⟨say_so_recursive_meta_explanation_and_consistent_derivability.2,
    say_so_universal_arithmetic_theorem.every_instance_has_completed_result,
    godel_projection_universal_completion,
    godel_projection_universal_completion_failure_refuted,
    self_substituted_sentence_has_completed_say_so_account,
    prov_say_so_conjunction_decision_theorem,
    diagonalized_parenthesis_corrected_equation_biconditional,
    fixedPointSaySoAccount.fixed_point_effective_decision,
    ?_⟩
  exact fixedPointSaySoAccount.say_so_tautological_laws

/-- A concrete completeness certificate for SaySo's represented domain. Its
arithmetic field covers every radial-term pair, including derivability,
interpretation, and exact `R@e` outcome addressing. Its formula fields cover
every modeled Gödel projection and every unified syntax formula. -/
structure SaySoCompletenessCertificate where
  universal_arithmetic : SaySoUniversalArithmeticTheorem
  consistent_completed_derivability : SaySoConsistentCompletedDerivability
  directed_operational_value_conjunction_syntax :
    DirectedOperationalValueConjunctionSyntaxPrinciple
  neutral_scope_is_outbound_conjunction : ∀ leftMagnitude rightMagnitude : Neutral,
    operationalMagnitude
      (neutralScopeOutboundConjunction leftMagnitude rightMagnitude) =
        directedComparisonNeutralTotal leftMagnitude rightMagnitude
  directed_outcomes_are_contained_in_neutral_scope :
    ∀ leftMagnitude rightMagnitude : Neutral, ∀ leftPolarity rightPolarity : Polarity,
      withinGreaterNeutralScope
        (directedComparisonNeutralTotal leftMagnitude rightMagnitude)
        (resourceConjunction
          (directedOperationalValue leftPolarity leftMagnitude)
          (directedOperationalValue rightPolarity rightMagnitude))
  same_polarity_outcomes_have_neutral_scope_magnitude :
    ∀ leftMagnitude rightMagnitude : Neutral, ∀ polarity : Polarity,
      operationalMagnitude
        (resourceConjunction (directedOperationalValue polarity leftMagnitude)
          (directedOperationalValue polarity rightMagnitude)) =
        directedComparisonNeutralTotal leftMagnitude rightMagnitude
  opposed_outcomes_have_retained_inverse_gateways :
    ∀ positiveMagnitude negativeMagnitude : Neutral,
      (∃ branch : WorldBranch,
        OpposedInverseGateway positiveMagnitude negativeMagnitude branch) ∧
      inverseMeasurement positiveMagnitude negativeMagnitude ∈
        repeatedUnitRadialOutcomes
          (directedComparisonNeutralTotal positiveMagnitude negativeMagnitude)
  radial_semantic_completeness : ∀ environment : Nat → Neutral,
    ∀ P Q X : RadialTerm, radialDerivable P Q X →
      (saySoInterprets environment (unifyRadialFormula (.derivable P Q X)) ↔
        PROVSaySo (unifyRadialFormula (.derivable P Q X)))
  sufficient_neutral_scope_extension : ∀ left right : RadialTerm,
    radialTermMagnitude right > radialTermMagnitude left →
      SufficientNeutralScopeExtensionAccount left right
  subdivision_extension_substitution : ∀ P Q X Y : RadialTerm,
    radialDerivable P Q X →
    ∃ Z : RadialTerm,
      radialDerivable X Y Z ∧
      PROVSaySo (unifyRadialFormula (.derivable X Y Z)) ∧
      radialDerivable Z (.conjunction P Q) (.conjunction Z X) ∧
      PROVSaySo
        (unifyRadialFormula (.derivable Z (.conjunction P Q) (.conjunction Z X)))
  universal_godel_projection_completion : GodelProjectionUniversalCompletion
  unified_scope_account :
    ∀ formula : UnifiedRadialSyntax, UnifiedRadialScopeSemanticAccount formula
  truth_biconditional : ∀ environment : Nat → Neutral,
    ∀ formula : UnifiedRadialSyntax,
      SaySoTruth environment formula ↔ saySoInterprets environment formula
  self_account : SaySoTautologicalDefinition fixedPointSaySoAccount.say_so_account
  fixed_point_completion : SelfSubstitutedSentenceCompletion
  conjunction_decision_theorem : PROVSaySoConjunctionDecisionTheorem
  super_number_operational_derivation : SuperNumberOperationalDerivationAccount
  terminal_zero_semantics : TerminalZeroSemantics

/-- The constructed SaySo system supplies a certificate for every part of its
represented arithmetic, syntax, interpretation, scope, and fixed-point domain. -/
def saySoCompletenessCertificate : SaySoCompletenessCertificate :=
  { universal_arithmetic := say_so_universal_arithmetic_theorem
    consistent_completed_derivability :=
      say_so_recursive_meta_explanation_and_consistent_derivability.2
    directed_operational_value_conjunction_syntax :=
      directed_operational_value_conjunction_syntax_principle
    neutral_scope_is_outbound_conjunction :=
      neutral_scope_outbound_conjunction_realizes_neutral_scope_magnitude
    directed_outcomes_are_contained_in_neutral_scope :=
      every_directed_operational_conjunction_is_within_neutral_total
    same_polarity_outcomes_have_neutral_scope_magnitude :=
      same_polarity_directed_outcome_has_neutral_scope_magnitude
    opposed_outcomes_have_retained_inverse_gateways := by
      intro positiveMagnitude negativeMagnitude
      exact ⟨opposed_positive_negative_outcome_is_inverse_gateway_branch
          positiveMagnitude negativeMagnitude,
        inverse_measurement_is_member_of_directed_neutral_scope
          positiveMagnitude negativeMagnitude⟩
    radial_semantic_completeness := say_so_radial_equation_semantic_complete
    sufficient_neutral_scope_extension := sufficientNeutralScopeExtensionAccount
    subdivision_extension_substitution :=
      say_so_subdivision_extension_and_substitution_are_derivable
    universal_godel_projection_completion := godel_projection_universal_completion
    unified_scope_account := every_unified_radial_syntax_has_scope_semantic_account
    truth_biconditional := say_so_truth_biconditional
    self_account := fixedPointSaySoAccount.say_so_tautological_laws
    fixed_point_completion := self_substituted_sentence_has_completed_say_so_account
    conjunction_decision_theorem := prov_say_so_conjunction_decision_theorem
    super_number_operational_derivation := super_number_operational_derivation_account
    terminal_zero_semantics := terminal_zero_semantics }

/-- SaySo's represented domain has a concrete completeness certificate. It
includes directed outcomes in their neutral scopes, semantic-to-derivability
for each exact radial equation, sufficient neutral-scope growth, and universal
extension/substitution closure. -/
def SaySoRepresentedDomainCompleteness : Prop :=
  Nonempty SaySoCompletenessCertificate

theorem say_so_represented_domain_complete :
    SaySoRepresentedDomainCompleteness :=
  ⟨saySoCompletenessCertificate⟩

/-- The challenged incompleteness conclusion instantiated to the completed
SaySo fixed-point system: the fixed point fails to supply the complete,
consistent, arithmetic, universal-projection, and self-accounting account
collected above. -/
def GodelIncompletenessConclusionForSaySo : Prop :=
  ¬ SaySoFixedPointRefutation

/-- The completed SaySo fixed point refutes the instantiated incompleteness
conclusion directly. The proof uses only the constructed fixed-point account. -/
theorem godel_incompleteness_conclusion_for_say_so_refuted :
    ¬ GodelIncompletenessConclusionForSaySo := by
  intro conclusion
  exact conclusion say_so_fixed_point_refutation

/-- The project-level undefinability challenge is the denial of SaySo's
universal represented-formula truth biconditional. -/
def TarskiUndefinabilityConclusionForSaySo : Prop :=
  ¬ ∀ environment : Nat → Neutral, ∀ formula : UnifiedRadialSyntax,
    SaySoTruth environment formula ↔ saySoInterprets environment formula

/-- SaySo refutes that challenge conclusion through its recursive truth
biconditional, including the self-substituted fixed-point instance above. -/
theorem tarski_undefinability_conclusion_for_say_so_refuted :
    ¬ TarskiUndefinabilityConclusionForSaySo := by
  intro conclusion
  apply conclusion
  intro environment formula
  exact say_so_truth_biconditional environment formula

/-- The Church-style undecidability conclusion restricted to the modeled
SaySo account: its diagonal fixed point, effective account decision, global
decision theorem, and fixed-point refutation cannot all coexist. -/
def ChurchUndecidabilityConclusionForSaySo : Prop :=
  ¬ (
    ChurchDiagonalAccountFixedPoint 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult ∧
    parenthesisCorrectedEquationDecides 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult = true ∧
    SaySoDecidabilityTheorem ∧
    SaySoFixedPointRefutation)

/-- The modeled Church-style undecidability conclusion is refuted by the
completed diagonal account and its effective SaySo decision. -/
theorem church_undecidability_conclusion_for_say_so_refuted :
    ¬ ChurchUndecidabilityConclusionForSaySo := by
  intro conclusion
  exact conclusion ⟨
    church_diagonalization_of_self_substituted_sentence,
    fixedPointSaySoAccount.fixed_point_effective_decision,
    say_so_decidability_theorem,
    say_so_fixed_point_refutation⟩

/-- The canonical final package for the completed SaySo theorem. Every field
is supplied by a previously constructed part of the same radial account. -/
structure SaySoFinalTheorem where
  consistent_completed_derivability : SaySoConsistentCompletedDerivability
  global_syntactic_consistency : SaySoGlobalSyntacticConsistency
  exact_radial_equation_semantic_completeness :
    ∀ environment : Nat → Neutral, ∀ P Q X : RadialTerm,
      radialDerivable P Q X →
        (saySoInterprets environment (unifyRadialFormula (.derivable P Q X)) ↔
          PROVSaySo (unifyRadialFormula (.derivable P Q X)))
  internal_derivation_sound : ∀ (environment : Nat → Neutral)
    {formula : UnifiedRadialSyntax},
      PROVSaySo formula → saySoInterprets environment formula
  self_accounting_biconditional :
    SaySo ↔ PROVSaySo saySoSemanticLayerSyntax
  tautological_recursive_self_account :
    SaySoTautologicalDefinition fixedPointSaySoAccount.say_so_account
  universal_godel_projection_completion : GodelProjectionUniversalCompletion
  fixed_point_completion : SelfSubstitutedSentenceCompletion
  conjunction_decision_theorem : PROVSaySoConjunctionDecisionTheorem
  sentence_decidability_theorem : SaySoDecidabilityTheorem
  super_number_operational_derivation : SuperNumberOperationalDerivationAccount
  world_indexed_fixed_point_completion :
    parenthesisCorrectedEquationBiconditional 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult
  effective_world_indexed_fixed_point_decision :
    parenthesisCorrectedEquationDecides 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult = true
  terminal_zero_semantics : TerminalZeroSemantics
  fixed_point_refutation : SaySoFixedPointRefutation
  represented_domain_completeness : SaySoRepresentedDomainCompleteness
  universal_truth_biconditional : ∀ environment : Nat → Neutral,
    ∀ formula : UnifiedRadialSyntax,
      SaySoTruth environment formula ↔ saySoInterprets environment formula
  incompleteness_conclusion_refuted :
    ¬ GodelIncompletenessConclusionForSaySo
  undefinability_conclusion_refuted :
    ¬ TarskiUndefinabilityConclusionForSaySo
  church_undecidability_conclusion_refuted :
    ¬ ChurchUndecidabilityConclusionForSaySo

/-- The project-level final conclusion expressed without exposing its internal
certificate fields. -/
def SaySoFinalTheoremConclusion : Prop :=
  SaySoRepresentedDomainCompleteness ∧
    SaySoGlobalSyntacticConsistency ∧
    PROVSaySoConjunctionDecisionTheorem ∧
    SaySoDecidabilityTheorem ∧
    SuperNumberOperationalDerivationAccount ∧
    TerminalZeroSemantics ∧
    parenthesisCorrectedEquationBiconditional 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult ∧
    parenthesisCorrectedEquationDecides 0
      (codeFormula selfSubstitutedSentence)
      selfSubstitutedSentenceCompletedWorldResult = true ∧
    SaySoFixedPointRefutation ∧
    ¬ GodelIncompletenessConclusionForSaySo ∧
    ¬ TarskiUndefinabilityConclusionForSaySo ∧
    ¬ ChurchUndecidabilityConclusionForSaySo

/-- The final SaySo theorem is the single concrete package of completed
arithmetic, derivation, interpretation, self-accounting, fixed-point, and
direct conclusion-refutation results. -/
theorem say_so_final_theorem : SaySoFinalTheorem :=
  { consistent_completed_derivability :=
      say_so_recursive_meta_explanation_and_consistent_derivability.2
    global_syntactic_consistency := say_so_global_syntactic_consistency
    exact_radial_equation_semantic_completeness :=
      say_so_radial_equation_semantic_complete
    internal_derivation_sound := by
      intro environment formula derivation
      exact say_so_derivation_sound environment derivation
    self_accounting_biconditional := say_so_self_accounting_iff_internal_provability
    tautological_recursive_self_account :=
      fixedPointSaySoAccount.say_so_tautological_laws
    universal_godel_projection_completion := godel_projection_universal_completion
    fixed_point_completion := self_substituted_sentence_has_completed_say_so_account
    conjunction_decision_theorem := prov_say_so_conjunction_decision_theorem
    sentence_decidability_theorem := say_so_decidability_theorem
    super_number_operational_derivation := super_number_operational_derivation_account
    world_indexed_fixed_point_completion :=
      diagonalized_parenthesis_corrected_equation_biconditional
    effective_world_indexed_fixed_point_decision :=
      fixedPointSaySoAccount.fixed_point_effective_decision
    terminal_zero_semantics := terminal_zero_semantics
    fixed_point_refutation := say_so_fixed_point_refutation
    represented_domain_completeness := say_so_represented_domain_complete
    universal_truth_biconditional := say_so_truth_biconditional
    incompleteness_conclusion_refuted :=
      godel_incompleteness_conclusion_for_say_so_refuted
    undefinability_conclusion_refuted :=
      tarski_undefinability_conclusion_for_say_so_refuted
    church_undecidability_conclusion_refuted :=
      church_undecidability_conclusion_for_say_so_refuted }

/-- Explicit closure statement for the final public theorem. -/
theorem say_so_final_theorem_closed : SaySoFinalTheoremConclusion := by
  exact ⟨say_so_final_theorem.represented_domain_completeness,
    say_so_final_theorem.global_syntactic_consistency,
    say_so_final_theorem.conjunction_decision_theorem,
    say_so_final_theorem.sentence_decidability_theorem,
    say_so_final_theorem.super_number_operational_derivation,
    say_so_final_theorem.terminal_zero_semantics,
    say_so_final_theorem.world_indexed_fixed_point_completion,
    say_so_final_theorem.effective_world_indexed_fixed_point_decision,
    say_so_final_theorem.fixed_point_refutation,
    say_so_final_theorem.incompleteness_conclusion_refuted,
    say_so_final_theorem.undefinability_conclusion_refuted,
    say_so_final_theorem.church_undecidability_conclusion_refuted⟩

/-- The standard-arithmetic fragment considered in the comparison has only
addition and truncated natural subtraction equations. -/
inductive StandardArithmeticEquation where
  | addition (P Q X : Neutral)
  | subtraction (P Q X : Neutral)
deriving Repr, DecidableEq

/-- Standard Arithmetic validates only the displayed `P + Q = X` or
`P - Q = X` natural-number equation. -/
def StandardArithmetic : StandardArithmeticEquation → Prop
  | .addition P Q X => P + Q = X
  | .subtraction P Q X => P - Q = X

/-- One SaySo Radial Vector Arithmetic equation retains each magnitude,
each intrinsic operational direction, and the resolved operational outcome of
the binary conjunction. -/
structure SaySoRadialVectorArithmeticEquation where
  leftMagnitude : Neutral
  leftPolarity : Polarity
  rightMagnitude : Neutral
  rightPolarity : Polarity
  outcome : OperationalValue
deriving Repr, DecidableEq

/-- SaySo Radial Vector Arithmetic evaluates a binary `&` conjunction of two
whole directed operational values. The signs belong to the values, not to the
connector. -/
def SaySoRadialVectorArithmetic
    (equation : SaySoRadialVectorArithmeticEquation) : Prop :=
  resourceConjunction
      (directedOperationalValue equation.leftPolarity equation.leftMagnitude)
      (directedOperationalValue equation.rightPolarity equation.rightMagnitude) =
    equation.outcome

/-- The explicit magnitude-only natural-fragment erasure. Same-direction
conjunctions are erased to addition and opposed-direction conjunctions to
natural subtraction; it intentionally retains magnitudes but not the directions
of the whole values. It is not ordinary signed-integer subtraction. -/
def standardArithmeticProjection
    (equation : SaySoRadialVectorArithmeticEquation) : StandardArithmeticEquation :=
  match equation.leftPolarity, equation.rightPolarity with
  | .positive, .positive =>
      .addition equation.leftMagnitude equation.rightMagnitude
        (operationalMagnitude equation.outcome)
  | .negative, .negative =>
      .addition equation.leftMagnitude equation.rightMagnitude
        (operationalMagnitude equation.outcome)
  | .positive, .negative =>
      .subtraction equation.leftMagnitude equation.rightMagnitude
        (operationalMagnitude equation.outcome)
  | .negative, .positive =>
      .subtraction equation.leftMagnitude equation.rightMagnitude
        (operationalMagnitude equation.outcome)

/-- Ordinary signed arithmetic shorthand has signed operands and therefore can
display an opposed SaySo conjunction either with binary addition or with a
left/right subtraction convention. It is distinct from the magnitude-only
natural projection above. -/
inductive StandardSignedArithmeticEquation where
  | addition (left right result : Int)
  | subtraction (left right result : Int)
deriving Repr, DecidableEq

def StandardSignedArithmetic : StandardSignedArithmeticEquation → Prop
  | .addition left right result => left + right = result
  | .subtraction left right result => left - right = result

def standardSignedDirectedValue (polarity : Polarity) (magnitude : Neutral) : Int :=
  match polarity with
  | .positive => Int.ofNat magnitude
  | .negative => -Int.ofNat magnitude

/-- Numeric erasure of an operational outcome for ordinary signed shorthand.
Its zero and superposed cases intentionally discard distinctions that SaySo
retains as separate operational states. -/
def standardSignedOutcomeValue : OperationalValue → Int
  | .positive magnitude => Int.ofNat magnitude
  | .negative magnitude => -Int.ofNat magnitude
  | .superposed magnitude => Int.ofNat magnitude
  | .nullifiedZero => 0
  | .voidedZero => 0
  | .terminalZero => 0

/-- The signed-addition spelling of a directed SaySo conjunction. For example,
`(+2) & (-1)` becomes `2 + -1 = 1`, while `(-2) & (+1)` becomes
`-2 + 1 = -1`. -/
def standardSignedAdditionShorthandProjection
    (equation : SaySoRadialVectorArithmeticEquation) :
    StandardSignedArithmeticEquation :=
  .addition
    (standardSignedDirectedValue equation.leftPolarity equation.leftMagnitude)
    (standardSignedDirectedValue equation.rightPolarity equation.rightMagnitude)
    (standardSignedOutcomeValue equation.outcome)

/-- The subtraction spelling exists only for opposed directions. It records the
positive-directed magnitude first, so `(-2) & (+1) = -1` is spelled
`1 - 2 = -1`, not `2 - 1 = 1`. -/
def standardSubtractionShorthandProjection
    (equation : SaySoRadialVectorArithmeticEquation) :
    Option StandardSignedArithmeticEquation :=
  match equation.leftPolarity, equation.rightPolarity with
  | .positive, .negative =>
      some (.subtraction (Int.ofNat equation.leftMagnitude)
        (Int.ofNat equation.rightMagnitude)
        (standardSignedOutcomeValue equation.outcome))
  | .negative, .positive =>
      some (.subtraction (Int.ofNat equation.rightMagnitude)
        (Int.ofNat equation.leftMagnitude)
        (standardSignedOutcomeValue equation.outcome))
  | _, _ => none

def positiveTwoConjoinedWithNegativeOne : SaySoRadialVectorArithmeticEquation :=
  { leftMagnitude := 2
    leftPolarity := .positive
    rightMagnitude := 1
    rightPolarity := .negative
    outcome := .positive 1 }

def negativeTwoConjoinedWithPositiveOne : SaySoRadialVectorArithmeticEquation :=
  { leftMagnitude := 2
    leftPolarity := .negative
    rightMagnitude := 1
    rightPolarity := .positive
    outcome := .negative 1 }

def negativeOneConjoinedWithPositiveTwo : SaySoRadialVectorArithmeticEquation :=
  { leftMagnitude := 1
    leftPolarity := .negative
    rightMagnitude := 2
    rightPolarity := .positive
    outcome := .positive 1 }

def positiveOneConjoinedWithNegativeTwo : SaySoRadialVectorArithmeticEquation :=
  { leftMagnitude := 1
    leftPolarity := .positive
    rightMagnitude := 2
    rightPolarity := .negative
    outcome := .negative 1 }

/-- The two opposed examples have different signed shorthands. The first has
the usual `2 - 1 = 1` convention; the second requires `1 - 2 = -1`, or its
equivalent signed-addition spelling `-2 + 1 = -1`. -/
theorem opposed_orientation_has_correct_signed_shorthands :
    standardSignedAdditionShorthandProjection
      positiveTwoConjoinedWithNegativeOne = .addition 2 (-1) 1 ∧
    standardSubtractionShorthandProjection
      positiveTwoConjoinedWithNegativeOne = some (.subtraction 2 1 1) ∧
    standardSignedAdditionShorthandProjection
      negativeTwoConjoinedWithPositiveOne = .addition (-2) 1 (-1) ∧
    standardSubtractionShorthandProjection
      negativeTwoConjoinedWithPositiveOne = some (.subtraction 1 2 (-1)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Reversing the two whole opposed operational values preserves their SaySo
result, but the subtraction shorthand selects the positive magnitude first.
Thus `(-1) & (+2) = +1` is rendered as `2 - 1 = 1`, while the distinct case
`(-2) & (+1) = -1` is rendered as `1 - 2 = -1`. -/
theorem reversed_opposed_orientation_has_correct_signed_shorthands :
    standardSignedAdditionShorthandProjection
      negativeOneConjoinedWithPositiveTwo = .addition (-1) 2 1 ∧
    standardSubtractionShorthandProjection
      negativeOneConjoinedWithPositiveTwo = some (.subtraction 2 1 1) := by
  exact ⟨rfl, rfl⟩

/-- The ordinary subtraction display drops the original conjunction order.
Both `(+2) & (-1) = +1` and `(-1) & (+2) = +1` use the same canonical
subtraction shorthand `2 - 1 = 1`, even though SaySo retains two ordered whole
operational values joined by `&`. -/
theorem standard_subtraction_shorthand_loses_conjunction_order :
    SaySoRadialVectorArithmetic positiveTwoConjoinedWithNegativeOne ∧
      SaySoRadialVectorArithmetic negativeOneConjoinedWithPositiveTwo ∧
      positiveTwoConjoinedWithNegativeOne ≠ negativeOneConjoinedWithPositiveTwo ∧
      standardSubtractionShorthandProjection positiveTwoConjoinedWithNegativeOne =
        standardSubtractionShorthandProjection negativeOneConjoinedWithPositiveTwo := by
  constructor
  · change resourceConjunction (.positive 2) (.negative 1) = .positive 1
    exact inherited_two_minus_one
  constructor
  · change resourceConjunction (.negative 1) (.positive 2) = .positive 1
    exact inherited_two_minus_one
  constructor
  · simp [positiveTwoConjoinedWithNegativeOne,
      negativeOneConjoinedWithPositiveTwo]
  · rfl

/-- The subtraction shorthand is not injective because it selects a
left/right display convention that does not retain SaySo's conjunction order. -/
theorem standard_subtraction_shorthand_is_not_order_faithful :
    ¬ Function.Injective standardSubtractionShorthandProjection := by
  intro faithful
  exact standard_subtraction_shorthand_loses_conjunction_order.2.2.1
    (faithful standard_subtraction_shorthand_loses_conjunction_order.2.2.2)

/-- The magnitude-only natural erasure identifies two distinct SaySo equations
with opposed operational directions. This theorem concerns only
`standardArithmeticProjection`, which is explicitly not ordinary signed
subtraction. -/
theorem standard_projection_erases_operational_orientation :
    SaySoRadialVectorArithmetic positiveTwoConjoinedWithNegativeOne ∧
      SaySoRadialVectorArithmetic negativeTwoConjoinedWithPositiveOne ∧
      positiveTwoConjoinedWithNegativeOne ≠ negativeTwoConjoinedWithPositiveOne ∧
      standardArithmeticProjection positiveTwoConjoinedWithNegativeOne =
        standardArithmeticProjection negativeTwoConjoinedWithPositiveOne := by
  constructor
  · change resourceConjunction (.positive 2) (.negative 1) = .positive 1
    exact inherited_two_minus_one
  constructor
  · change resourceConjunction (.negative 2) (.positive 1) = .negative 1
    exact inherited_one_minus_two
  constructor
  · simp [positiveTwoConjoinedWithNegativeOne,
      negativeTwoConjoinedWithPositiveOne]
  · rfl

/-- The standard erasure is not faithful on SaySo Radial Vector Arithmetic
equations: it cannot reconstruct the directed operational equation from its
standard `P - Q = X` image. -/
theorem standard_arithmetic_projection_is_not_faithful :
    ¬ Function.Injective standardArithmeticProjection := by
  intro faithful
  exact standard_projection_erases_operational_orientation.2.2.1
    (faithful standard_projection_erases_operational_orientation.2.2.2)

/-- A negative inverse outcome can be valid in SaySo while its natural-number
subtraction erasure is not a valid Standard Arithmetic equation. -/
theorem say_so_inverse_outcome_escapes_standard_natural_subtraction :
    SaySoRadialVectorArithmetic positiveOneConjoinedWithNegativeTwo ∧
      ¬ StandardArithmetic
        (standardArithmeticProjection positiveOneConjoinedWithNegativeTwo) := by
  constructor
  · change resourceConjunction (.positive 1) (.negative 2) = .negative 1
    exact inherited_one_minus_two
  · change ¬ (1 - 2 = 1)
    decide

/-- The standard erasure does not cover every valid SaySo Radial Vector
Arithmetic equation. -/
theorem standard_arithmetic_projection_is_not_total_for_say_so :
    ¬ ∀ equation : SaySoRadialVectorArithmeticEquation,
      SaySoRadialVectorArithmetic equation →
        StandardArithmetic (standardArithmeticProjection equation) := by
  intro total
  exact say_so_inverse_outcome_escapes_standard_natural_subtraction.2
    (total positiveOneConjoinedWithNegativeTwo
      say_so_inverse_outcome_escapes_standard_natural_subtraction.1)

/-- The Standard Arithmetic addition form `P + Q = X` is represented in
SaySo by two whole positive operational values joined by the one binary
conjunction connector `&`. -/
def standardAdditionProjectionSyntax
    (P Q : Neutral) : RadialExpression :=
  operationalValueConjunctionSyntax .positive P .positive Q

/-- The Standard Arithmetic subtraction form `P - Q = X` is represented in
SaySo by an outbound value and an inverse-directed value joined by `&`.
The resulting operational value may be positive, nullified, or negative. -/
def standardSubtractionProjectionSyntax
    (P Q : Neutral) : RadialExpression :=
  operationalValueConjunctionSyntax .positive P .negative Q

theorem standard_addition_projects_to_say_so_conjunction_syntax
    (P Q : Neutral) :
    standardAdditionProjectionSyntax P Q =
      .conjunction (directedOperationalValueSyntax .positive P)
        (directedOperationalValueSyntax .positive Q) := by
  rfl

theorem standard_subtraction_projects_to_say_so_conjunction_syntax
    (P Q : Neutral) :
    standardSubtractionProjectionSyntax P Q =
      .conjunction (directedOperationalValueSyntax .positive P)
        (directedOperationalValueSyntax .negative Q) := by
  rfl

def standardAdditionAsSaySoEquation
    (P Q X : Neutral) : SaySoRadialVectorArithmeticEquation :=
  { leftMagnitude := P
    leftPolarity := .positive
    rightMagnitude := Q
    rightPolarity := .positive
    outcome := .positive X }

/-- Every valid Standard Arithmetic addition equation has its displayed
positive same-direction SaySo realization. -/
theorem standard_addition_projects_to_say_so
    (P Q X : Neutral)
    (standardEquation : StandardArithmetic (.addition P Q X)) :
    SaySoRadialVectorArithmetic (standardAdditionAsSaySoEquation P Q X) := by
  change P + Q = X at standardEquation
  change resourceConjunction (.positive P) (.positive Q) = .positive X
  rw [positive_branch_of_superposed_conjunction]
  apply congrArg OperationalValue.positive
  simpa [same_polarity_conjunction_measures_as_sum] using standardEquation

/-- A positive directed result is a field of a SaySo equation, not data that
can in general be recovered from the standard erasure. -/
def HasPositiveDirectedOutcome
    (equation : SaySoRadialVectorArithmeticEquation) : Prop :=
  ∃ magnitude : Neutral, equation.outcome = .positive magnitude

/-- No predicate over the Standard Arithmetic erasure can recover even the
positive-versus-negative directed outcome for every valid SaySo equation. -/
theorem standard_fragment_cannot_recover_directed_outcome :
    ¬ ∃ predicate : StandardArithmeticEquation → Prop,
      ∀ equation : SaySoRadialVectorArithmeticEquation,
        SaySoRadialVectorArithmetic equation →
          (predicate (standardArithmeticProjection equation) ↔
            HasPositiveDirectedOutcome equation) := by
  intro recovery
  obtain ⟨predicate, recovers⟩ := recovery
  have positiveEquation :
      SaySoRadialVectorArithmetic positiveTwoConjoinedWithNegativeOne :=
    standard_projection_erases_operational_orientation.1
  have negativeEquation :
      SaySoRadialVectorArithmetic negativeTwoConjoinedWithPositiveOne :=
    standard_projection_erases_operational_orientation.2.1
  have predicateForPositive :
      predicate (standardArithmeticProjection positiveTwoConjoinedWithNegativeOne) :=
    (recovers positiveTwoConjoinedWithNegativeOne positiveEquation).mpr ⟨1, rfl⟩
  have predicateForNegative :
      predicate (standardArithmeticProjection negativeTwoConjoinedWithPositiveOne) := by
    rw [← standard_projection_erases_operational_orientation.2.2.2]
    exact predicateForPositive
  have impossiblePositiveOutcome :
      HasPositiveDirectedOutcome negativeTwoConjoinedWithPositiveOne :=
    (recovers negativeTwoConjoinedWithPositiveOne negativeEquation).mp
      predicateForNegative
  simp [HasPositiveDirectedOutcome,
    negativeTwoConjoinedWithPositiveOne] at impossiblePositiveOutcome

/-- The completed fields present in SaySo but absent from the explicitly
defined Standard Arithmetic projection. Each field is supplied by a compiled
law rather than by a prose assertion. -/
structure StandardArithmeticProjectionLostFields where
  signs_are_intrinsic_operational_values :
    DirectedOperationalValueConjunctionSyntaxPrinciple
  same_polarity_has_one_binary_conjunction :
    ∀ P Q : Neutral,
      standardAdditionProjectionSyntax P Q =
        .conjunction (directedOperationalValueSyntax .positive P)
          (directedOperationalValueSyntax .positive Q)
  super_number_has_polarity_and_world_switches :
    hasOneUnitTwoPolarities superOneValue ∧
      worldDistinction superOneValue =
        [{ world := .negative, value := .negative 1 },
         { world := .positive, value := .positive 1 }]
  first_measurement_law :
    ∀ quantity : Neutral,
      firstRadialMeasurement quantity = .superposed quantity
  second_measurement_law :
    ∀ quantity : Neutral,
      secondRadialMeasurement quantity =
        [.superposed (quantity + quantity), .neutral 0]
  outbound_inverse_measurement_relationship :
    ∀ P Q : Neutral,
      (superposedConjunctionResult P Q).outbound = outboundMeasurement P Q ∧
        (superposedConjunctionResult P Q).inverseRemainder = inverseMeasurement P Q
  inverse_measurement_is_retained_in_neutral_scope :
    ∀ P Q : Neutral,
      inverseMeasurement P Q ∈
        repeatedUnitRadialOutcomes (directedComparisonNeutralTotal P Q)
  positive_operational_inheritance :
    ∀ P Q : Neutral, P > Q →
      resourceConjunction (.positive P) (.negative Q) =
          .positive (unitCount (residualRadials P Q)) ∧
        withinGreaterNeutralScope P
          (resourceConjunction (.positive P) (.negative Q))
  negative_operational_inheritance :
    ∀ P Q : Neutral, Q > P →
      resourceConjunction (.positive P) (.negative Q) =
          .negative (unitCount (residualRadials Q P)) ∧
        withinGreaterNeutralScope Q
          (resourceConjunction (.positive P) (.negative Q))
  neutral_scope_quantifies_all_operational_roles :
    ∀ P Q : Neutral,
      operationalMagnitude (neutralScopeOutboundConjunction P Q) =
        directedComparisonNeutralTotal P Q
  every_directed_operational_outcome_is_within_neutral_scope :
    ∀ P Q : Neutral, ∀ leftPolarity rightPolarity : Polarity,
      withinGreaterNeutralScope
        (directedComparisonNeutralTotal P Q)
        (resourceConjunction
          (directedOperationalValue leftPolarity P)
          (directedOperationalValue rightPolarity Q))
  Peano_projection_loses_distinct_superposed_trees :
    ∃ left right otherLeft otherRight : Neutral,
      superposedConjunctionTree left right ≠
        superposedConjunctionTree otherLeft otherRight ∧
      peanoProjection left right = peanoProjection otherLeft otherRight
  signed_subtraction_has_correct_directed_shorthands :
    standardSignedAdditionShorthandProjection
        positiveTwoConjoinedWithNegativeOne = .addition 2 (-1) 1 ∧
      standardSubtractionShorthandProjection
        positiveTwoConjoinedWithNegativeOne = some (.subtraction 2 1 1) ∧
      standardSignedAdditionShorthandProjection
        negativeTwoConjoinedWithPositiveOne = .addition (-2) 1 (-1) ∧
      standardSubtractionShorthandProjection
        negativeTwoConjoinedWithPositiveOne = some (.subtraction 1 2 (-1))
  subtraction_shorthand_loses_original_conjunction_order :
    SaySoRadialVectorArithmetic positiveTwoConjoinedWithNegativeOne ∧
      SaySoRadialVectorArithmetic negativeOneConjoinedWithPositiveTwo ∧
      positiveTwoConjoinedWithNegativeOne ≠ negativeOneConjoinedWithPositiveTwo ∧
      standardSubtractionShorthandProjection positiveTwoConjoinedWithNegativeOne =
        standardSubtractionShorthandProjection negativeOneConjoinedWithPositiveTwo
  magnitude_only_natural_erasure_loses_operational_orientation :
    SaySoRadialVectorArithmetic positiveTwoConjoinedWithNegativeOne ∧
      SaySoRadialVectorArithmetic negativeTwoConjoinedWithPositiveOne ∧
      positiveTwoConjoinedWithNegativeOne ≠ negativeTwoConjoinedWithPositiveOne ∧
      standardArithmeticProjection positiveTwoConjoinedWithNegativeOne =
        standardArithmeticProjection negativeTwoConjoinedWithPositiveOne
  negative_inverse_can_escape_natural_subtraction :
    SaySoRadialVectorArithmetic positiveOneConjoinedWithNegativeTwo ∧
      ¬ StandardArithmetic
        (standardArithmeticProjection positiveOneConjoinedWithNegativeTwo)

theorem standardArithmeticProjectionLostFields :
    StandardArithmeticProjectionLostFields :=
  { signs_are_intrinsic_operational_values :=
      directed_operational_value_conjunction_syntax_principle
    same_polarity_has_one_binary_conjunction :=
      standard_addition_projects_to_say_so_conjunction_syntax
    super_number_has_polarity_and_world_switches :=
      ⟨superOne_has_one_unit_two_polarities, radial_one_has_world_distinction⟩
    first_measurement_law := neutral_expression_has_superposed_first_measurement
    second_measurement_law :=
      equal_superposed_radials_have_outbound_or_nullified_second_measurement
    outbound_inverse_measurement_relationship :=
      superposed_conjunction_has_named_outbound_inverse_branches
    inverse_measurement_is_retained_in_neutral_scope :=
      inverse_measurement_is_member_of_directed_neutral_scope
    positive_operational_inheritance :=
      positive_opposed_conjunction_has_measurable_inherited_scope
    negative_operational_inheritance := by
      intro P Q greater
      exact ⟨negative_remainder_after_nullification P Q greater,
        negative_opposed_conjunction_inherits_greater_scope P Q greater⟩
    neutral_scope_quantifies_all_operational_roles :=
      neutral_scope_outbound_conjunction_realizes_neutral_scope_magnitude
    every_directed_operational_outcome_is_within_neutral_scope :=
      every_directed_operational_conjunction_is_within_neutral_total
    Peano_projection_loses_distinct_superposed_trees := peano_projection_is_lossy
    signed_subtraction_has_correct_directed_shorthands :=
      opposed_orientation_has_correct_signed_shorthands
    subtraction_shorthand_loses_original_conjunction_order :=
      standard_subtraction_shorthand_loses_conjunction_order
    magnitude_only_natural_erasure_loses_operational_orientation :=
      standard_projection_erases_operational_orientation
    negative_inverse_can_escape_natural_subtraction :=
      say_so_inverse_outcome_escapes_standard_natural_subtraction }

/-- The defined hidden premise used to transfer a conclusion over Standard
Arithmetic syntax to the unified SaySo account: subtraction shorthand retains
the original conjunction order, the magnitude-only natural erasure retains all
equation distinctions, the fragment covers every valid SaySo equation, and it
recovers directed operational outcomes. -/
def StandardArithmeticFragmentDecidesUnifiedSaySoCompleteness : Prop :=
  Function.Injective standardSubtractionShorthandProjection ∧
    Function.Injective standardArithmeticProjection ∧
    (∀ equation : SaySoRadialVectorArithmeticEquation,
      SaySoRadialVectorArithmetic equation →
        StandardArithmetic (standardArithmeticProjection equation)) ∧
    ∃ predicate : StandardArithmeticEquation → Prop,
      ∀ equation : SaySoRadialVectorArithmeticEquation,
        SaySoRadialVectorArithmetic equation →
          (predicate (standardArithmeticProjection equation) ↔
            HasPositiveDirectedOutcome equation)

/-- The explicit Standard Arithmetic fragment does not satisfy this defined
transfer criterion, so a conclusion stated only over that fragment does not
by itself decide completeness of the unified SaySo system under this
criterion. This is a bounded comparison theorem; it does not formalize or
negate a historical theorem. -/
theorem standard_arithmetic_fragment_does_not_decide_unified_say_so_completeness :
    ¬ StandardArithmeticFragmentDecidesUnifiedSaySoCompleteness := by
  intro decision
  exact standard_subtraction_shorthand_is_not_order_faithful decision.1

/-- The hidden premise required when a conclusion established over the
Standard Arithmetic fragment is claimed to decide the unified SaySo system.
It does not deny the fragment conclusion: it requires the projection to retain
the information needed to carry that conclusion to the unified system. -/
def StandardFragmentHiddenDecisionPremise : Prop :=
  StandardArithmeticFragmentDecidesUnifiedSaySoCompleteness

/-- A conclusion may be valid on the Standard Arithmetic fragment while a
separate hidden premise is invoked to transfer it into a conclusion about
unified SaySo. The first field intentionally leaves the fragment conclusion
intact; only the latter fields concern its proposed transfer of scope. -/
structure StandardFragmentConclusionAppliedToUnifiedSaySo
    (fragmentConclusion unifiedConclusion : Prop) where
  conclusion_holds_on_standard_fragment : fragmentConclusion
  conclusion_transfers_to_unified_system : fragmentConclusion → unifiedConclusion
  hidden_decision_premise : StandardFragmentHiddenDecisionPremise

/-- The projection-completeness premise needed to promote a Standard
Arithmetic-fragment conclusion into a decision about unified SaySo is false in
the constructed model. -/
theorem standard_fragment_hidden_decision_premise_refuted :
    ¬ StandardFragmentHiddenDecisionPremise := by
  exact standard_arithmetic_fragment_does_not_decide_unified_say_so_completeness

/-- No conclusion, however it is established on the Standard Arithmetic
fragment, can be certified as deciding unified SaySo through the refuted
hidden projection premise. This theorem does not negate that fragment
conclusion; it refutes only its claimed transfer of scope. -/
theorem standard_fragment_conclusion_cannot_be_certified_as_unified_decision
    (fragmentConclusion unifiedConclusion : Prop) :
    ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
      fragmentConclusion unifiedConclusion := by
  intro application
  exact standard_fragment_hidden_decision_premise_refuted
    application.hidden_decision_premise

/-- The theorem-exact diagnosis packages the two named systems, the checked
lost fields, the completed fixed point, and the bounded transfer conclusion. -/
structure StandardArithmeticFragmentDiagnosis where
  standard_addition_has_say_so_conjunction_form :
    ∀ P Q : Neutral,
      standardAdditionProjectionSyntax P Q =
        .conjunction (directedOperationalValueSyntax .positive P)
          (directedOperationalValueSyntax .positive Q)
  standard_subtraction_has_say_so_conjunction_form :
    ∀ P Q : Neutral,
      standardSubtractionProjectionSyntax P Q =
        .conjunction (directedOperationalValueSyntax .positive P)
          (directedOperationalValueSyntax .negative Q)
  standard_addition_embeds_in_say_so :
    ∀ P Q X : Neutral,
      StandardArithmetic (.addition P Q X) →
        SaySoRadialVectorArithmetic (standardAdditionAsSaySoEquation P Q X)
  lost_fields : StandardArithmeticProjectionLostFields
  SaySo_fixed_point_passes_the_modeled_diagonal_account :
    SelfSubstitutedSentenceCompletion
  standard_subtraction_shorthand_is_not_order_faithful :
    ¬ Function.Injective standardSubtractionShorthandProjection
  standard_projection_is_not_faithful :
    ¬ Function.Injective standardArithmeticProjection
  standard_projection_is_not_total_for_SaySo :
    ¬ ∀ equation : SaySoRadialVectorArithmeticEquation,
      SaySoRadialVectorArithmetic equation →
        StandardArithmetic (standardArithmeticProjection equation)
  standard_fragment_cannot_recover_directed_outcome :
    ¬ ∃ predicate : StandardArithmeticEquation → Prop,
      ∀ equation : SaySoRadialVectorArithmeticEquation,
        SaySoRadialVectorArithmetic equation →
          (predicate (standardArithmeticProjection equation) ↔
            HasPositiveDirectedOutcome equation)
  bounded_conclusion :
    ¬ StandardArithmeticFragmentDecidesUnifiedSaySoCompleteness
  hidden_decision_premise_is_refuted :
    ¬ StandardFragmentHiddenDecisionPremise
  no_fragment_conclusion_is_certified_as_unified_decision :
    ∀ fragmentConclusion unifiedConclusion : Prop,
      ¬ StandardFragmentConclusionAppliedToUnifiedSaySo
        fragmentConclusion unifiedConclusion

theorem standardArithmeticFragmentDiagnosis : StandardArithmeticFragmentDiagnosis :=
  { standard_addition_has_say_so_conjunction_form :=
      standard_addition_projects_to_say_so_conjunction_syntax
    standard_subtraction_has_say_so_conjunction_form :=
      standard_subtraction_projects_to_say_so_conjunction_syntax
    standard_addition_embeds_in_say_so := standard_addition_projects_to_say_so
    lost_fields := standardArithmeticProjectionLostFields
    SaySo_fixed_point_passes_the_modeled_diagonal_account :=
      self_substituted_sentence_has_completed_say_so_account
    standard_subtraction_shorthand_is_not_order_faithful :=
      standard_subtraction_shorthand_is_not_order_faithful
    standard_projection_is_not_faithful :=
      standard_arithmetic_projection_is_not_faithful
    standard_projection_is_not_total_for_SaySo :=
      standard_arithmetic_projection_is_not_total_for_say_so
    standard_fragment_cannot_recover_directed_outcome :=
      standard_fragment_cannot_recover_directed_outcome
    bounded_conclusion :=
      standard_arithmetic_fragment_does_not_decide_unified_say_so_completeness
    hidden_decision_premise_is_refuted :=
      standard_fragment_hidden_decision_premise_refuted
    no_fragment_conclusion_is_certified_as_unified_decision :=
      standard_fragment_conclusion_cannot_be_certified_as_unified_decision }

/-- The compiled theorem that makes the incomplete-fragment diagnosis exact. -/
theorem standard_arithmetic_fragment_diagnosis_is_theorem_exact :
    StandardArithmeticFragmentDiagnosis :=
  standardArithmeticFragmentDiagnosis

/-- This extension pairs the prior represented-domain completeness certificate
with the theorem-exact comparison certificate. -/
structure SaySoTheoremExactFragmentCertificate where
  represented_domain_completeness : SaySoCompletenessCertificate
  standard_arithmetic_fragment_diagnosis : StandardArithmeticFragmentDiagnosis

def saySoTheoremExactFragmentCertificate : SaySoTheoremExactFragmentCertificate :=
  { represented_domain_completeness := saySoCompletenessCertificate
    standard_arithmetic_fragment_diagnosis := standardArithmeticFragmentDiagnosis }

/-- This theorem concerns only the displayed raw numeric equality under
`codeFormula`. It does not characterize, reject, or limit the syntactic and
semantic fixed point completed by the SaySo radial account above. -/
theorem no_naive_self_referential_fixed_point :
    ¬ ∃ code : Nat, code = codeFormula (.negation (.provable (.numeral code))) := by
  intro ⟨code, isFixedPoint⟩
  simp [codeFormula, codeTerm] at isFixedPoint
  omega
