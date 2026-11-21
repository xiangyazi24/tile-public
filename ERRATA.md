# Errata

This file lists the errors found in the three papers formalized in this repository, and the
corrections that the repository proves. Every item names the Lean declarations that prove the
corrected statement, refute the printed one, or carry the replacement argument; all of them are in
the import closure of the default target `Tile`. Items without such a declaration (typographical
slips, and readings that remain open) are not listed.

Each item gives the printed claim with its location, what is wrong, the corrected statement, and the
Lean declarations. The tag says what kind of item it is:

- **[statement]**: a printed statement is false, ill-formed or inconsistent as written;
- **[proof]**: the statement holds, but a step of the printed argument does not go through as
  written, and a replacement argument is proved.

Counterexamples are small explicit witnesses; no claim of minimality is made. None of the items
below is a counterexample to a main theorem of a paper, except where the item says that the main
theorem as printed is false (MPSTWW14 Theorem 1.3, MW17 Theorem 1.2, MW17 Theorem 6.1 in its
printed form).

Editions: MPSTWW14 page numbers refer to the 44-page long edition (arXiv:1304.1679), with the SODA
location where it differs; MW17 to arXiv:1702.00353v2; MRW20 to arXiv:2002.04012v1. The proceedings
texts of MW17 and MRW20 were not compared.

## 1. MPSTWW14: Intrinsic universality in tile self-assembly requires cooperation

### 1.1 Theorem 1.3, target class [statement]

- **Printed** (p. 4; SODA p. 754): "There is a 3D tile set U such that U is intrinsically universal
  at temperature 1 for the class of all 2D aTAM tile assembly systems."
- **Problem.** The class contains the 2D temperature-2 system of Theorem 1.6, which by Theorem 1.6
  no 3D temperature-1 system simulates. The two statements contradict each other. The paragraph
  before Theorem 1.3, Conjecture 1.4, and the title and first paragraph of Section 4
  ("T = (T, σ, 1)") all fix the intended class as 2D temperature-1 systems.
- **Correction.** There is a fixed finite 3D tile set at temperature 1 with a computable compiler
  from finite descriptions of 2D temperature-1 systems to scale, finite seed and decoder table, such
  that the emitted system simulates the target; every 2D temperature-1 system with a finite seed is
  simulated.
- **Lean.** Printed statement refuted: `Tile.Negative.PrintedErrata.printed_theorem_1_3_false`
  (no 3D temperature-1 tile set is even pointwise universal for all 2D aTAM systems) and
  `Tile.Negative.PrintedErrata.printed_executable_theorem_1_3_false` (the same for an executable
  compiler). Corrected theorem:
  `Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable`.

### 1.2 Cross-dimensional representation, §2.3 [statement]

- **Printed** (p. 11; SODA p. 757): for d = d′ − 1 the map f : ℤ^{d′} → ℤ^d is displayed as
  (x_0, …, x_{d−1}, 0), followed by a domain test for clean mapping.
- **Problem.** The displayed value has d + 1 coordinates, so the formula is ill-typed, and the
  domain test mixes dimensions. Read as dropping the last coordinate, the condition bounds no
  simulator height at all.
- **Correction (convention).** The 2D target is embedded as the plane z = 0 of the simulator's
  block grid, and clean mapping is required in the 3D block grid: every occupied block is a
  represented block or a face neighbour of one. This follows the prose (face-adjacent fuzz, no
  diagonal fuzz) and is stronger than testing adjacency after projection. The corrected
  Theorem 1.3 is proved under this stronger condition, so it holds under both readings; the 3D
  negative theorems (Theorems 1.2, 1.5 and 1.6 in 3D) are proved under this convention. In two
  dimensions the convention is the identity.
- **Lean.** `Tile.Blocks.MapsCleanlyTo`, `Tile.Blocks.SliceEmbedding.plane2In3` (definitions);
  used by `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3` and
  `Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable`.

### 1.3 Footnote 3 [statement]

- **Printed** (p. 11; SODA p. 757): "Every assembly of S represents some assembly of T."
- **Problem.** The block representation is partial, so even a one-tile simulator assembly can map
  to the empty configuration, which is not an assembly.
- **Correction.** The induced map returns a configuration; that the images of producible
  simulator assemblies are producible target assemblies follows from the simulation conditions.
- **Lean.** `Tile.Blocks.Representation.represented`;
  `Tile.Simulation.EquivalentProductions.image_sound`,
  `Tile.Simulation.EquivalentProductions.image_complete`.

### 1.4 Lemma 3.3 (window movie lemma), conclusion (2) [statement]

- **Printed** (p. 15; SODA Lemma 3.1, p. 759): "β′_L ∪ α_R with β′_L = β_L − c".
- **Problem.** The second hybrid translates the seed. Counterexample: a single blank tile type, a
  one-tile seed, no attachments, two translated windows. Both movies are empty, but the printed
  second hybrid moves the only seed tile away from its fixed position, so it is not producible.
- **Correction.** Keep each output in its own seed frame, α_L ∪ (β_R − c) and β_L ∪ (α_R + c),
  and include the seed's own boundary events in the movie-agreement hypothesis.
- **Lean.** Counterexample:
  `Tile.Movies.Counterexamples.TranslatedSeed.printed_second_hybrid_not_producible`; the repaired
  hybrid on the same example:
  `Tile.Movies.Counterexamples.TranslatedSeed.repaired_second_hybrid_producible`; corrected lemma:
  `Tile.Movies.seededWindowMovieLemma`.

### 1.5 Corollary 3.4 [statement]

- **Printed** (p. 17): the corollary of Lemma 3.3 with the same second conclusion.
- **Problem.** It inherits the seed translation of item 1.4 (same example).
- **Correction.** The corrected conclusions, with agreement of the bond-forming submovies.
- **Lean.** `Tile.Negative.PrintedErrata.printed_corollary_3_4_false`; corrected:
  `Tile.Movies.seededBondWindowMovieLemma`.

### 1.6 Figure 3, the merge algorithm [proof]

- **Printed** (pp. 16–17; SODA Algorithm 1, pp. 759–760): the pseudocode proving Lemma 3.3.
- **Problem.** It does not define the output the lemma needs: it starts from the empty assembly
  rather than the seed; it compares movie positions in the two windows without translating one into
  the other's frame; it reads M[k] before the exhaustion test (a sequence of l assemblies has l − 1
  placements); it advances one face at a time although one placement can expose several faces at
  once; after the movie is exhausted it still appends placements from the discarded side; a loop
  that "returns" does not define an infinite output; for a general finite seed nothing places the
  seed on one retained side, and seed-owned boundary bonds have no placement event.
- **Correction.** Start at the seed; one atomic batch per placement; guard before lookup; filter
  every placement by its side, also after the last movie event; synchronize infinite inputs by
  finite blocks; record the whole seed interface as one time-zero event set. Proved for all four
  combinations of finite and infinite inputs.
- **Lean.** `Tile.Movies.finiteSeededWindowMovieLemma`,
  `Tile.Movies.OmegaSynchronization.omegaSeededWindowMovieLemma`,
  `Tile.Movies.finiteLeftOmegaRightSeededWindowMovieLemma`,
  `Tile.Movies.omegaLeftFiniteRightSeededWindowMovieLemma`.

### 1.7 The count in §3.4 [proof]

- **Printed** (p. 19; SODA p. 762): "6m" glue positions and "(6m)!" orders.
- **Problem.** This counts a planar cut (2 orientations × 3 block rows × m cells). The proof is for
  a 3D simulator, where clean fuzz also permits the two z-neighbour blocks of the represented arm
  and a cut meets each block in m² cells: the carrier has 2 × 5 × m² = 10m² slots.
- **Correction.** The theorem survives: with 10m² slots, bond events confined to the five-block
  cross, and a proof that the surviving batches are singletons (so flattening the slot order loses
  no simultaneity), the pigeonhole argument goes through.
- **Lean.** `Tile.Negative.flatArmSlotCapacity_three` (the slot count 10m²),
  `Tile.Negative.ThreeD.bondBatch3_events_singleton_of_flat` (singleton batches).

### 1.8 Condition (1) and the following paragraph [proof]

- **Printed** (pp. 20–21; SODA pp. 762–763): the fingers are connected "through the keystone
  supertile, and possibly also through its west fuzz region", followed by a west-to-east separator
  without bonds.
- **Problem.** A positive-bond path can connect the two fingers entirely through the western fuzz
  column without entering the keystone. Already at scale 1, with the keystone at block (1, 0) and
  the fingers at (1, ±1), the chain (m, m), (m − 1, m), (m − 1, m − 1), …, (m − 1, −1), (m, −1) lies
  in the west column, is legal face-adjacent fuzz, never triggers the printed condition, and blocks
  the asserted separator.
- **Correction.** Use the first event that connects the north and south port families of the whole
  two-column region (in 3D, over all three permitted heights).
- **Lean.** `Tile.Negative.Counterexamples.WestBypass.printed_inference_false` (the printed
  condition fails and the separator does not exist); repaired separator:
  `Tile.Negative.exists_boxSeparator_of_not_boxPortCritical`.

### 1.9 Section 4: finite seeds [proof]

- **Printed** (p. 23): Section 4 assumes |σ| = 1, while Theorem 1.3 and the paper's definition of a
  system (p. 8) allow any finite stable seed.
- **Problem.** No reduction from finite seeds to single-tile seeds is given. Re-seeding a black-box
  simulation does not suffice.
- **Correction.** Root a finite temperature-1 seed at one of its tiles, grow the rest along a
  positive-bond history, lift that history through the canonical representatives, and re-seed both
  systems at the two reached states, preserving production, cleanliness, terminality and the
  representative families.
- **Lean.** `Tile.ATAM.System.SingletonRoot.exists_singleton_rooting`,
  `Tile.Simulation.CanonicalTailBasis.Simulates.reseed_of_canonicalTail`,
  `Tile.Simulation.CanonicalPointwiseUniversalAt.finiteSeed_of_singleton`.

### 1.10 Figure 13, the encoder pseudocode [statement]

- **Printed** (p. 28, long edition only): "Print 'n'" is unconditional, so a binding candidate also
  prints a no-binding marker, and the candidate-number print is outside its loop.
- **Problem.** The pseudocode disagrees with the adjacent text, which says that exactly one of
  n, y, f is printed per candidate.
- **Correction.** Implement the text, in both the normalized and the grouped source layout.
- **Lean.** Encoders with parsers that invert them:
  `Tile.Construction.Encoding.BindingMatrix.parse_encode`,
  `Tile.Construction.Encoding.BindingMatrix.SourceLayout.parse_encode`.

### 1.11 Figure 12, worked example [statement]

- **Printed** (p. 28): the south field of t_2 is "Sn0n1n2n3f4".
- **Problem.** The south glue of t_2 binds the north faces of t_0 and t_1, not t_4.
- **Correction.** "Sy0f1n2n3n4". The other nineteen fields agree with the figure.
- **Lean.** `Tile.Construction.Encoding.BindingMatrix.figure12_t2_south_corrected`,
  `Tile.Construction.Encoding.BindingMatrix.figure12_t2_south_rejects_printed_field`,
  `Tile.Construction.Encoding.BindingMatrix.figure12_all_twenty_rows_corrected`.

### 1.12 Output sides of the seed [statement]

- **Printed** (§4.2.6, p. 35, and Figure 22, p. 38; compare §4.2.5, p. 34): the seed exports an
  output superside on each side "which has a non-zero strength glue", while an ordinary supertile
  stops building an output side when every candidate is marked n.
- **Problem.** The two rules disagree. A single tile with one positive north glue that nothing binds
  is a valid target; its north side has no partner, and the seed rule would start a child block that
  can never decode.
- **Correction.** Use "some tile actually binds this side" in both places.
- **Lean.** `Tile.Construction.Seed.DeadGlueSideCriterion.compiler_sideCriterion_strictly_stronger`
  (the two criteria differ, on the valid one-tile code
  `Tile.Construction.Seed.DeadGlueSideCriterion.deadGlueCode_valid`).

### 1.13 The representation function, §4.2.8 [statement]

- **Printed** (p. 39; compare pp. 29 and 33): "If there is a tile in the center … R follows the path
  back down the probe and to the point that a tile number is selected."
- **Problem.** Claiming the centre and selecting the tile number are two events, and p. 29 says the
  first does not determine the second. Between them the point the decoder is told to find does not
  exist, so the printed R is undefined on the blocks where the construction spends most of its time.
- **Correction.** As on p. 33: a block represents empty space until its selection is complete.
  "An occupied centre implies a decoded block" is false for this construction and is carried as a
  hypothesis where it is needed.
- **Lean.** `Tile.Construction.Seed.C7CommitmentFreshness.decoded_of_centre_occupied`,
  `Tile.Construction.Seed.C7CommitmentFreshness.centre_vacant_of_undecoded`.

## 2. MW17: The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation

T_N is the flipped-L system of Section 3, `MW17.FlippedL.system N`.

### 2.1 Theorem 1.2 [statement]

- **Printed** (p. 6, repeated p. 42): "Let M be any Turing machine that halts on all inputs x in time
  t(|x|) using space s(|x|). There is no pair (V, B_M) …" with conditions 1 and 2.
- **Problem.** False for a machine that accepts every input in one step: with t(n) = 1,
  s(n) = n + 1 and B(n) = max(2, n + 1), the fixed two-tile system with seed A at (0, 0) and one
  attachment H at (1, 0) satisfies conditions 1 and 2 for every input. The proof of Section 7 needs
  accepted inputs with arbitrarily large prescribed time.
- **Correction.** Add the hypothesis "for every K there is an accepted input x with t(|x|) ≥ K".
  Everything else is unchanged. The right-scanning machine of Section 7 satisfies the hypothesis.
- **Lean.** `Tile.MW17.ErrataProofSteps.printed_thm_1_2_false`; corrected: `MW17.thm_1_2`;
  the hypotheses are satisfiable: `MW17.scanRight_satisfies_thm_1_2_hypotheses`.

### 2.2 Definition 2.2 and its use in Sections 5–6 [proof]

- **Printed** (p. 6): "A path P is producible if asm(P) ∪ σ is producible."
- **Problem.** This does not imply that P can grow in its listed order. Example: one tile type, seed
  at (0, −1), path [(1, 0), (0, 0)]; the union is producible, but the first listed tile has no
  occupied neighbour. Sections 5 and 6 use producible paths as growth histories.
- **Correction.** Work with seed-anchored paths that grow in order (path cells initially empty, the
  first tile bonds to the seed, consecutive tiles bond, every tile is in the tile set). The main
  theorems are about systems, not paths, and do not depend on this choice.
- **Lean.** `Tile.MW17.ErrataProofSteps.eFour_printed_chronology_false`; repaired predicate:
  `MW17.GrowsFrom`.

### 2.3 Lemma 2.5 [statement]

- **Printed** (p. 10): "For all integer k ≥ i, q_{k+(j−i)} = q_k + →P_iP_j."
- **Problem.** At k = i the positions agree but the tile types need not. In T_1, the two-tile path
  consisting of an arm tile followed by the corner tile, with i = 0, j = 1, is a counterexample.
- **Correction.** The position identity for k ≥ i; identity of tiles for k > i. (The same slip is
  in MRW20 Lemma B.2, item 3.23.)
- **Lean.** `Tile.MW17.ErrataProofSteps.eOne_printed_false`; repaired:
  `Tile.MW17.ErrataProofSteps.eOne_position_period`,
  `Tile.MW17.ErrataProofSteps.eOne_typed_period_after_endpoint`; general form:
  `Tile.ATAM.Paths.TypedPath.pumpWord_period`.

### 2.4 Definition 5.1 [statement]

- **Printed** (p. 16): "(V⁺_P, V⁻_P) is a partition of V_P."
- **Problem.** The midpoint test can select a vertical bond, whose output side is neither east nor
  west. Example: path (0, 0), (1, 0), (1, 1) grown from seed (0, −1); glue 1 passes the test and
  lies in neither set.
- **Correction.** Visibility is restricted to horizontal bonds, classified by direction. No later
  argument needs a vertical visible bond.
- **Lean.** `Tile.MW17.ErrataProofSteps.eTwo_printed_false`; repaired: `MW17.Visible`,
  `MW17.VSide`.

### 2.5 Lemma 5.2 [statement]

- **Printed** (pp. 17–20): conclusion x_{P_i} > x_{P_j} on tile coordinates.
- **Problem.** Example: one tile type, seed (0, −1), path (0, 0), (1, 0), (1, 1), (0, 1), (−1, 1),
  (−1, 2), with i = 0, j = 3, k = 5: glue 0 is in V⁺, glue 3 in V⁻, and both source tiles have
  x = 0.
- **Correction.** The strict inequality holds for the glue midpoints; on tile coordinates only ≥
  holds. The later arguments use the midpoint version.
- **Lean.** `MW17.lemma_5_2_printed_false`; repaired: `MW17.lemma_5_2`, `MW17.lemma_5_2_weak`.

### 2.6 Lemma 5.5 and Corollary 5.6 [statement]

- **Printed** (pp. 21–23): "Then V⁺_{P_{0,…,j}} ⊆ V⁺_Q" (visibility survives pumping).
- **Problem.** Visibility relative to a prefix is not preserved by pumping. Example (one tile type):
  seed (1, 0), path (1, 1), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1), (0, 0), (0, −1), (1, −1), (2, −1),
  i = 7, j = 8; the new bond (1, −1) → (2, −1) hides glue 0, which is visible in P_{0..8}. The mirror
  image refutes Corollary 5.6. Three further steps of the printed proof fail: a leftmost tile of
  σ ∪ asm(P_{0..j}) may be a seed tile; the point (x_A, y_B) lies on the curve, not in the open
  component; and the positive x-component of →P_iP_j and the use of Lemma 5.3 compare glues visible
  in different paths (on the same example, P_j − P_i = (−2, 0)).
- **Correction.** Pumping preserves the visibility of the glues the blocking argument uses: glues
  visible relative to the whole original path, under the column order and positive displacement that
  the repeated-glue construction of Lemma 5.8 supplies. Nothing is claimed for glues visible only in
  a prefix.
- **Lean.** `MW17.lemma_5_5_printed_false`, `MW17.corollary_5_6_printed_false`; proof steps:
  `Tile.MW17.ErrataProofSteps.eSevenPositiveHorizontalComponentFalse`,
  `Tile.MW17.ErrataProofSteps.eSevenContrapositiveLineOrderFalse`; replacement:
  `Tile.MW17.pump_keeps_visible_signed`, `Tile.MW17.pump_keeps_visible_of_rep`.

### 2.7 Lemma 5.8 and footnote 15 [proof]

- **Printed** (p. 23): "The m × m seed supertile region contains (0, 0)", and the clearance estimate
  2K(3m + 1) + 2m + 3 < Nm.
- **Problem.** Legal fuzz allows simulator seed tiles in the four neighbouring blocks, so the seed
  need not lie in the origin block: there is a scale-2 simulation with equivalent productions whose
  seed has a tile at (2, 0). Once the whole seed is caged in the five-block cross, the printed
  estimate fails at N = 10K for (K, m) = (1, 1), (1, 2), (2, 1).
- **Correction.** Cage the whole seed in [−m, 2m)²; for |U| ≥ 2 the shorter estimate
  K(6m + 1) + 2m + 3 < Nm suffices at N ≥ 10K, and a one-type system cannot satisfy the shape
  hypotheses at all. The constant 10|U| of Theorem 6.1 is thereby recovered.
- **Lean.** `Tile.MW17.Errata.SeedFuzz.simulator_seed_outside_origin_block`;
  `MW17.WholeSeedCage.core_whole_original_seed_support_cage`,
  `MW17.TenBound.short_window_clearance_of_ten`, `MW17.shapeFacts_false_of_singleton_inventory`.

### 2.8 Lemma 5.10 and Theorem 5.11 [proof]

- **Printed** (pp. 25–32), clause (ii), "turns right (respectively, left) from …" and "R has a lower
  visible glue on ℓ than P".
- **Problem.** The first-turn condition does not cover a path that first leaves on the opposite side
  and later rejoins (which is how Theorem 5.11 and Case 3 apply it), and the retained endpoint has no
  successor to turn against. Read literally, the lower visible glue must be a glue of R; it can
  instead be the junction bond between the retained branch and R. Local example: one tile type,
  seed (6, 2), m = 1, branch (7, −1), (7, 0), (7, 1), (7, 2), continuation (8, 0), (9, 0), (9, 1), …,
  (9, 10): the only lower visible glue is the joining bond. The example is local; it is not a
  simulator. At point P9 of the proof (the paper's numbering of its case tree) the argument does not
  check that the branch starts at the next position of the reference path, as Definition 5.9
  requires.
- **Correction.** Splice at the last contact, use an endpoint-aware turn test that includes the last
  attempted tile, look for the lower glue in the concatenated path starting at the junction, and
  prove the P9 condition separately. The proved lemma also returns the visibility of the omitted last
  edge relative to the retained word, which Case 3 needs (item 2.10).
- **Lean.** `MW17.Lemma510Local.local_counterexample`; repaired: `MW17.lemma_5_10_fullvis`,
  `MW17.lemma_5_10_suffix`, `MW17.thm_5_11`, `MW17.thm_5_11_suffix`; ingredients:
  `MW17.DLastContact.last_contact_exists`, `MW17.DLastContact.splice_isPath`, `MW17.Turns.TurnAt`,
  `MW17.LeafP9.leaf`.

### 2.9 Theorem 6.1 [statement]

- **Printed** (p. 33): "There is no tileset U, scale factor m, seed σ and m-block supertile
  representation function R_m such that for all N ≥ 10|U|, dom(R*_m(σ)) = dom(σ_N) and
  {dom(R*_m(α)) : α ∈ A_□[U]} = {dom(β) : β ∈ A_□[T_N]}."
- **Problem.** (a) Quantifier order: one seed and one representation are required to work for all
  N ≥ 10|U|; one fixed system cannot have the terminal shapes of every T_N, so the printed statement
  holds for a trivial reason. The proof (p. 34) fixes U, then N, then lets σ, m, R depend on N.
  (b) In that order the shape-only statement is false: a fixed tile set of six types gives, for every
  N, a scale-2 system with exactly the seed shape and terminal shapes of T_N (its seed contains a rail
  of length 2N + 3 that decodes to empty space and is not clean fuzz). No other threshold in place of
  10|U| helps. (c) The constant: see item 2.7.
- **Correction.** For every planar temperature-1 system S, every N ≥ 10|S|, every scale m and every
  valid m-block representation R onto T_N: if the represented seed has the shape of σ_N, and the
  seed and every producible terminal assembly of S map cleanly, then the represented terminal shapes
  of S differ from those of T_N. The production-equivalence form, which Theorem 1.1 uses, and the
  all-clean form are corollaries. Seed cleanliness cannot be dropped; whether terminal cleanliness
  can be dropped is open.
- **Lean.** `Tile.MW17.Errata.LatentRail.printed_thm_6_1_shape_only_false`; corrected:
  `MW17.thm_6_1`; corollaries: `MW17.not_equivalentProductions_flippedL`,
  `MW17.not_printedShapeData_of_globalClean`; seed cleanliness needed:
  `Tile.MW17.Errata.SeedCleanNecessary.seed_clean_necessary`; hypotheses jointly satisfiable:
  `Tile.MW17.Errata.ShapePremiseWitness.shape_ten_premises_satisfiable`.

### 2.10 Case 3 of the proof of Theorem 6.1 [proof]

- **Printed** (pp. 39–42): "P^{n+1}_{p,p+1,…} does not conflict with F^k_{f,f+1,…}, and does not
  conflict with P^k_{f,f+1,…}", and the offset curve "at L_∞ distance exactly 0.25" with the "length
  < 1 line segment" of Figures 6.4–6.5.
- **Problem.** Not conflicting with the assembly that contains a retained prefix does not imply not
  conflicting with the original, longer path. The step cannot be proved from the properties that
  Lemma 5.10 and Theorem 5.11 state about enclosing branches: there are explicit configurations
  (13 to 35 tile types, two to four paths) that satisfy all of them and violate the Case 3
  conclusion. None of them is a simulator of T_N. The offset curve is not specified enough to give
  the orthogonality and intersection properties used.
- **Correction.** A replacement argument that keeps the construction history of each branch, its
  stopping data and last-contact splices, using the strengthened Lemma 5.10 (item 2.8) and discrete
  last-contact data in place of the offset curve.
- **Lean.** `MW17.LemmaS.lemma_S`, `MW17.Comb.combination`, `MW17.StopGeo.stop_geo`,
  `MW17.GB4.section6_blocker_proof`; the resulting blocking assembly of Section 6:
  `MW17.section6_blocker`.

### 2.11 The reduction of Section 7 [proof]

- **Printed** (p. 43): the reduction from bounded Turing machine simulation to Theorem 6.1 at scale
  m = B_M(n).
- **Problem.** The rightmost occupied column r of a terminal assembly satisfies
  B(T − 1) + 1 ≤ r ≤ BT − 1, so the added north ray at r + 1 can land in macrocolumn T − 1 or T, and
  one system can have terminal assemblies of both kinds. Example: B = 3, t = 2, seed A at (2, 0),
  types A, D, E, F, H with terminal lines ADH and AEFH; the rays are at x = 5 and x = 6, in different
  scale-3 blocks.
- **Correction.** Use scale 2B(n) and shift the seed east by B(n) when t(n) is even; the target is
  then T_N with N + 1 = ⌊t(n)/2⌋ for every input, with at most two tile types added.
- **Lean.** Corrected reduction: `MW17.section7_shape_reduction` (with `MW17.parityShift`,
  `MW17.section7Seed`). The example above is not itself a Lean declaration.

## 3. MRW20: The program-size complexity of self-assembled paths

### 3.1 Theorem 1.1 and Corollary 1.2: width and height [statement]

- **Printed** (p. 3, restated p. 43; p. 4): "If P has vertical height or horizontal width at least
  (8|T|)^{4|T|+1}(5|σ| + 6) …" and "(88|T|)^{4|T|+1}".
- **Problem.** Width and height are not defined. Under the coordinate-extent reading (maximum minus
  minimum coordinate, as Definition 11 measures the height of a span) and under the occupied-columns
  reading, a lattice path differs by one unit.
- **Correction.** The theorems are proved with the hypothesis "extent at least the bound minus one",
  which covers both readings; the argument has the unit of room.
- **Lean.** `Tile.MRW20.theorem_1_1_finite`, `Tile.MRW20.theorem_1_1_omega`,
  `Tile.MRW20.corollary_1_2`, `Tile.MRW20.corollary_1_2_ray`, `Tile.MRW20.corollary_1_2_omega`,
  `Tile.MRW20.corollary_1_2_ray_omega`.

### 3.2 Producible paths [statement]

- **Printed** (p. 8): the prose requires P_0 to interact with a tile of σ; the displayed definition
  of 𝒫[T] omits this.
- **Correction.** Follow the prose: the first tile bonds to the seed and the path avoids the seed. At
  temperature 1, σ ∪ asm(P) is then produced in the path's order, so the two readings agree for
  anchored paths.
- **Lean.** `Tile.MRW20.ProduciblePath`, `Tile.MRW20.producible_produces`.

### 3.3 Theorem 2.2 [statement]

- **Printed** (p. 12): "Let c be a simple closed curve, then c cuts ℝ² into two connected
  components."
- **Problem.** ℝ² itself is connected: it is the complement of the image of c that has two
  components, with the curve as their common frontier. With "simple" meaning injective on all of
  [0, 1] (as defined earlier in the paper), a closed curve does not exist; the endpoints must be
  identified.
- **Correction.** For a loop injective on [0, 1) with c(0) = c(1), the complement of its image has
  exactly two connected components, each with frontier the curve.
- **Lean.** `Tile.MRW20.RealPlane.theorem_2_2` (an adapter to the Jordan curve theorem of the
  vendored development by Álvaro Begué in `Tile/External/Schoenflies/`).

### 3.4 Footnote 8: the obstacle set of visibility [statement]

- **Printed** (p. 12): obstacles are "any segment between two adjacent tiles of σ".
- **Problem.** This omits the unit segment between P_0 and the seed tile it bonds to. Under the
  printed obstacle set there are small instances satisfying the hypotheses of Lemma 3.1 and
  contradicting its conclusion, and likewise for Claims 3.3, 3.11 and 3.12.
- **Correction.** Add the P_0–seed segments. This changes visibility and shields only inside the
  proof; Theorem 1.1 constructs its own shields.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s02_anchor_obstacle_omitted`,
  `Tile.MRW20.ErrataProofSteps.s02_literal_obstacles_differ`.

### 3.5 After Definition 7 [proof]

- **Printed** (p. 14): "Since here P is simple", concluding x_{P_i} < x_{P_j}.
- **Problem.** Simplicity does not give it: the simple path (0, 0), (1, 0), (1, 1), (0, 1), (0, 2),
  (1, 2) has east bonds at indices 0 and 4 in the same column.
- **Correction.** South visibility gives distinct columns, and then the ordering lemma applies.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s05_printed_simplicity_inference_false`; repaired:
  `Tile.MRW20.south_visible_column_ne`.

### 3.6 Lemma 3.1, "Moreover" [statement]

- **Printed** (p. 14; restated p. 36): "If P is fragile, there is a path Q entirely contained in the
  workspace … such that P_{0..i}Q is a producible path and conflicts with P_{i+1..k}."
- **Problem.** Fragility can coexist with pumpability without such a Q. Four tile types S, A, B, C;
  seed S at (−1, 0); path A, C, C at (0, 0), (1, 0), (2, 0); shield (0, 1, 1): the alternative first
  tile B makes P fragile, but after A only C attaches at (1, 0), so every continuation agrees at the
  possible conflict position.
- **Correction.** P pumps with vector →P_iP_j, or there is a workspace conflict.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s43_printed_moreover_false`; corrected:
  `Tile.MRW20.lemma_3_1_full`, with the pumpable-or-fragile interface `Tile.MRW20.lemma_3_1`.

### 3.7 Definition of ρ, §3.2 [proof]

- **Printed** (p. 18): "The ray of vector →P_iP_j starting on l_i and going through pos(P_{i+1})
  intersects pos(P_{j+1})."
- **Problem.** For a downward pumping vector the ray starts above the origin of l_i. Example: path
  (0, 0), (1, 0), (1, −1), (2, −1), (3, −1), shield (0, 2, 3), vector (1, −1).
- **Correction.** For negative vertical displacement use the line through P_i and P_j.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s18_printed_ray_witness_false`; repaired:
  `Tile.MRW20.eligible_iff_ray`, `Tile.MRW20.IsShield.exists_dominant`.

### 3.8 Claim 3.5 [statement]

- **Printed** (p. 19): "m_0 > i + 1".
- **Problem.** This needs j < k, which is assumed only on p. 24. A straight three-vertex path with
  shield (0, 1, 1) violates it.
- **Correction.** Treat j = k first, using the pumping conclusion of Claim 3.11.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s17_printed_false`; repaired:
  `Tile.MRW20.IsShield.claim35`.

### 3.9 Claim 3.8, Case 2 [proof]

- **Printed** (p. 20): the visibility comparison of Case 2.
- **Problem.** The visibility argument does not give the comparison as written.
- **Correction.** Lift visibility at the dominant tile and compare with glue i.
- **Lean.** `Tile.MRW20.IsShield.dominant_lift`, `Tile.MRW20.IsShield.real_claim38`.

### 3.10 The route r, §3.2 [proof]

- **Printed** (p. 22): "S is nonempty".
- **Problem.** The height filter can remove every candidate. One tile type, seed (−1, 0), a
  sixteen-tile path with shield (0, 2, 14): every candidate ends at (2, 2) or (3, 2) and has a strict
  prefix or extension of the same height, so the printed S is empty while the unfiltered candidate
  family is not. Dropping the filter alone does not repair the argument: a maximal route in the path
  order alone does not preserve the containment needed in Claim 3.13.
- **Correction.** Choose a greatest route among all candidates, by height first and then by the
  path order.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s20_printed_family_empty`; selector:
  `Tile.MRW20.Route.exists_unique_succH_greatest`.

### 3.11 Claim 3.11 [proof]

- **Printed** (p. 24): glue i is "visible from both the north and the south".
- **Problem.** This does not follow when j = k: a seven-vertex path with shield (3, 5, 5) has
  glue 3 visible from the south but blocked to the north, under both the printed and the repaired
  obstacle sets.
- **Correction.** Prove the case j = k with the terminal glue column and a strip argument.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s22_printed_false`.

### 3.12 Claim 3.13, Case 2 [proof]

- **Printed** (p. 29): the needed point is taken from a conclusion about the whole curve d − v.
- **Problem.** The point needed lies on the translated suffix E[P_{j+1..k}] − v.
- **Correction.** Exclude full reverse tracking and prove the strict-side property on the translated
  suffix itself.
- **Lean.** `Tile.MRW20.Route.real_reverseTracking_false`,
  `Tile.MRW20.Route.real_caseTwo_suffix_germ`.

### 3.13 Claim 3.14 [proof]

- **Printed** (around p. 30): the common prefix before the first conflict supplies the conflicting
  tile.
- **Problem.** The common prefix can be empty. Two types A ≠ B with equal east/west glue, seed A at
  (−1, 0), path A, B, A, B, shield (0, 1, 2): the first conflict is at route index 0.
- **Correction.** Keep the actual first conflicting tile.
- **Lean.** `Tile.MRW20.ErrataExamples.f4ab_firstConflict`,
  `Tile.MRW20.ErrataExamples.f4ab_emptyCommonPrefix`; repaired:
  `Tile.MRW20.TwoWay.common_route_or_conflict`.

### 3.14 The special case [proof]

- **Printed** (around p. 36): the concatenation defining ρ ends with l_k + →P_iP_j; "σ ∪ P has no
  tile in the right-hand side of ρ + tv".
- **Problem.** With that ending the two ends of ρ differ by 2v; it should end with l_k − v. The
  second claim needs the boundary of the closed side treated separately: a straight five-tile path
  with shield (0, 2, 3) puts P_4 on the shifted cut.
- **Correction.** Track the nesting of the translated cuts and distinguish the strict side from the
  boundary.
- **Lean.** `Tile.MRW20.IsShield.rhoCut`, `Tile.MRW20.SpecialState.rho_nest`,
  `Tile.MRW20.SpecialState.tiles_right`.

### 3.15 Case A [proof]

- **Printed** (around p. 39): Case A cites Lemma B.1.
- **Problem.** Lemma B.1 is false as printed (item 3.22), and the closed copies of a path may touch
  at a seam.
- **Correction.** Prove the Case A pump directly, without Lemma B.1.
- **Lean.** `Tile.MRW20.IsShield.caseA_pumps`.

### 3.16 Case B reset [proof]

- **Printed** (p. 42): "can only intersect f_{n+1} at pos(P_{m_{n+1}})".
- **Problem.** In reachable configurations the intersection can be a whole unit segment (a 23-tile
  example with shield (0, 6, 21) has four unit edges in the intersection at its second reset; a
  12-tile example has one).
- **Correction.** Analyse intermediate and higher contacts explicitly, ending in either a reset or
  an exit through the special case.
- **Lean.** `Tile.MRW20.NoIntermediateContact`, `Tile.MRW20.IsShield.claimR_pump`.

### 3.17 Lemma 4.2 and its use in Lemma 4.3 [proof]

- **Printed** (pp. 44, 46): Lemma 4.2 asks for more than |T| + 1 west-visible glues; Lemma 4.3
  supplies at least |T| + 1.
- **Problem.** The call does not meet the hypothesis. Lemma 4.2 itself is true as printed.
- **Correction.** Prove Lemma 4.2 from at least |T| + 1 glues, which pigeonhole gives.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s06_call_site_threshold_gap`,
  `Tile.MRW20.ErrataProofSteps.s06_literal_statement_is_true`; repaired:
  `Tile.MRW20.Unconditional.lemma_4_2`.

### 3.18 Lemma 4.3 [statement]

- **Printed** (p. 46): the absolute bound x_0 ≤ |T| + |σ|.
- **Problem.** As a standalone lemma the bound is not translation invariant: four types, seed at
  (99, 0), a three-tile path at x = 100, 101, 102 (not pumpable, not fragile, last tile easternmost)
  has spans only on columns 100 and 101, so no x_0 ≤ 5 works. In the proof, a column affected by the
  seed need not carry a span, and a seed of s tiles can touch s + 1 side columns.
- **Correction.** State the bound relative to a reference column (inside Theorem 4.6, after
  normalizing coordinates, the two agree); allow exceptional columns; count the visibility loss over
  the columns where the seed actually blocks.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s09_printed_lemma_false`; repaired:
  `Tile.MRW20.Unconditional.lemma_4_3`; seed columns:
  `Tile.MRW20.SpanRemarkExample.singleton_seed_column_count`.

### 3.19 Lemma 4.5 [proof]

- **Printed** (p. 46): "Without loss of generality both have the up orientation"; s′ < n′.
- **Problem.** The reduction needs a reflection of the whole system (seed and tile faces), not of
  the spans alone. A single-edge up span has equal ends, so s′ < n′ should be s′ ≤ n′.
- **Correction.** Production, pumping and fragility are preserved by the lattice symmetries.
- **Lean.** `Tile.MRW20.pumpableOrFragile_transport_iff`,
  `Tile.MRW20.ErrataProofSteps.s12_single_edge_up_span`; repaired:
  `Tile.MRW20.Unconditional.lemma_4_5`.

### 3.20 Theorem 4.6 [proof]

- **Printed** (pp. 47–51): the proof of Theorem 4.6.
- **Problem.** A sentinel column x_{n+1} is added but h_{n+1} is not defined; in Case 1a visibility
  is shown for the prefix Q and Lemma 3.1 is applied to P; in Case 1b the argument continues with Q
  after defining the extreme prefix Q′, and the southern case needs the lowest tile; two pigeonhole
  counts use one fewer box than there are values (widths 0, …, X′ + 1; heights 0, …, h_d).
- **Correction.** First occurrences and half-open intervals; apply Lemma 3.1 to Q and lift the
  conclusion to P; count with the correct capacities and strict decrease. The printed constants have
  the slack.
- **Lean.** `Tile.MRW20.theorem_4_6_public`; cases and counts: `Tile.MRW20.case1a_core`,
  `Tile.MRW20.case1b_core`, `Tile.MRW20.case1b_count`, `Tile.MRW20.height_lt_of_noRepeat`,
  `Tile.MRW20.cone_count`.

### 3.21 Appendix A, the first step [proof]

- **Printed** (p. 52): "Since σ is a tile of P, P is also producible by T."
- **Problem.** With seed-disjoint paths, P cannot be the aTAM path once one of its tiles is the seed.
- **Correction.** Take the first tile of P as the seed, apply Theorem 1.1 to the rest of the path,
  and put the first tile back. This loses at most one unit of extent, which
  (88t)^{4t+1} ≥ (8t)^{4t+1} · 11 + 1 covers.
- **Lean.** `Tile.MRW20.theorem11Bound_one_succ_le_corollary12Bound`; the corollary:
  `Tile.MRW20.corollary_1_2`.

### 3.22 Lemma B.1 [statement]

- **Printed** (p. 52): a compact connected regular closed set S that does not overlap S + v does not
  overlap S + cv for any integer c ≠ 0.
- **Problem.** False with "overlap" meaning intersection of interiors, the sense of the cited
  source. S = [0, 1]² ∪ ([1, 2] × [1, 2]) ∪ ([2, 3] × [0, 1]) (three closed unit squares meeting at
  corners) and v = (1, 0): S and S + v have disjoint interiors, S and S + 2v do not.
- **Correction.** With "overlap" read as plain intersection the statement holds without the
  regularity hypothesis (Hopf, 1937): for every compact connected S ⊆ ℝ² and every v, if
  S ∩ (S + v) = ∅ then S ∩ (S + cv) = ∅ for every integer c ≠ 0. The path argument does not need
  the lemma (item 3.15).
- **Lean.** `Tile.MRW20.Errata.lemmaB1_false`, `Tile.MRW20.Errata.lemmaB1_counterexample`;
  corrected: `Tile.MRW20.Errata.lemmaB1_corrected`,
  `Tile.MRW20.Errata.lemmaB1_corrected_polyomino`.

### 3.23 Lemma B.2 [statement]

- **Printed** (p. 52): the periodicity of a pumped path, for k ≥ i.
- **Problem.** At k = i positions agree but tile types need not (two tiles A ≠ B at (0, 0), (1, 0)).
  The same slip is in MW17 Lemma 2.5 (item 2.3).
- **Correction.** Typed periodicity for k > i, positional periodicity for k ≥ i.
- **Lean.** `Tile.MRW20.ErrataProofSteps.s01_printed_full_tile_identity_false`; repaired:
  `Tile.ATAM.Paths.TypedPath.pumpWord_period`.

### 3.24 The two sides of a line [statement]

- **Printed** (p. 52): the two weak half-planes as the sides of a line.
- **Problem.** They share the line, so they are not the components of its complement.
- **Correction.** Use strict half-planes.
- **Lean.** `Tile.MRW20.CoveragePackaging.PaperGap.weak_sides_share_boundary`.

### 3.25 Crossing definition [statement]

- **Printed** (p. 53): the crossing condition is written with c(t) where c(z) is meant.
- **Problem.** Read literally, the glancing curve c(z) = (|z|, z) counts as crossing the vertical
  axis.
- **Correction.** c(z).
- **Lean.** `Tile.MRW20.CoveragePackaging.PaperGap.glancing_literal_crossesLeftToRight` (the
  printed definition accepts the glancing curve),
  `Tile.MRW20.CoveragePackaging.PaperGap.glancing_not_crossesLeftToRight` (the corrected one
  rejects it).

### 3.26 Definition 12, examples [statement]

- **Printed** (p. 53): the curve e of §2.5.4 is given as an example of Definition 12.
- **Problem.** e can have two south tails and no north tail (a three-vertex horizontal path with
  both glues south-visible gives such an e, bounded above), so it is not an example. No later proof
  applies Theorem B.3 to e.
- **Lean.** `Tile.MRW20.TwoSouthExample.no_definitionTwelve_realization`.

### 3.27 Theorem B.3 [statement]

- **Printed** (p. 53): the sides of a curve of Definition 12, with reference points (x_min, 0) and
  (x_max, 0).
- **Problem.** The reference points can lie on the curve (for c(t) = (0, t) both are (0, 0), and both
  printed sides are empty); sides that include the curve are closed shores, not components. In the
  proof, the odd-crossing rule needs separate treatment at points of the curve and for rays tangent
  to a corner; the connector along c shows that the closed shore is connected, not the open
  component; and east and west are swapped in "so far to the east … ℓ⁺" (for c(t) = (0, t) the
  north-east ray from (−1, 0) meets c and the one from (1, 0) never does).
- **Correction.** For reference points strictly outside the curve's x-range, the complement is
  exactly two nonempty open path-connected sides, and adding the curve gives two closed shores meeting
  exactly on it; for every curve of Definition 12, including non-integral placements.
- **Lean.** `Tile.Geometry.RealPlane.appendixB_vertical_printed_anchors`,
  `Tile.MRW20.ErrataProofSteps.s34_printed_compass_reversed`; corrected:
  `Tile.Geometry.RealPlane.theoremBThree_general`,
  `Tile.Geometry.RealPlane.appendixB_closed_shores_general`.

### 3.28 The final Fact of Appendix B [proof]

- **Printed** (p. 54): the vertical-ray Fact, used without proof.
- **Correction.** Proved for every curve of Definition 12, in the stronger strict-side form when the
  ray avoids the curve; with it, the consistency of path turns with curve turns (Definition 14).
- **Lean.** `Tile.Geometry.RealPlane.appendixB_verticalRayFact_general`,
  `Tile.Geometry.RealPlane.definition14_right_of_finitePath_general`.
