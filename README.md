# Green measure domination and radial moments of isotropic random walks

AI-generated verification project for the paper on Green measures. Andrea Motto initiated the investigation. OpenAI’s ChatGPT formulated the problem, generated the proof and counterexamples, and wrote the Lean code. No human authorship is claimed.

## Provenance

The archived source and verification log are preserved byte for byte for reproducibility. The opening comment of Green.lean describes an earlier draft under Andrea Motto’s name. This README supersedes that historical attribution. The recorded check was performed on 16 December 2026 with Lean 4.19.0 and mathlib v4.19.0. It covers formal declarations. Interpretation of the text, references, originality, and editorial questions require separate review.

## What to inspect

Start with the final namespace, `Manuscript`, in `Green.lean`. It states the results in real coordinates with explicit integrability. `Green` contains the underlying proofs in arbitrary nontrivial finite-dimensional real inner product spaces. The two namespaces are linked by proofs. The correspondence with natural-language text still requires mathematical judgment.

| Paper | Declarations in Manuscript | Reading |
| --- | --- | --- |
| Section 1 | `StepLaw`, `same_H`, `finite_iff`, `same_M`, `order_iff` | Points in real d-space, laws with densities, the initial visit, finite moments, and order on bounded Borel sets. |
| Theorem 1(i) | `theorem_1_i` | Both walks are transient. Domination implies a strictly smaller moment for the first walk. |
| Theorem 1(ii) | `theorem_1_ii`, `same_increment`, `Gains` | Two explicit quadratic Gaussian increments with the same scale, amplitude, and base. The first preserves the moment, and the other increases it. |
| Exact threshold | `threshold` | An equivalence for the class of transient pairs. Theorem 1(i) proves transience separately. |
| Lemma 2 | `normalization_positive`, `shell_defect`, `lemma_2` | The normalized potential off zero, with x − y, and the uniform ball bound. |
| Lemma 3 | `Endpoint`, `mixture_density`, `lemma_3` | One positive C and one positive amplitude cutoff work for the whole closed segment. The density bound holds almost everywhere. |
| Corollary 4 | `corollary_4_shells`, `VisitDensity`, `corollary_4_derivatives` | Opposite shell inequalities. Both derivative orderings and an equality radius require the additional profile hypotheses. |
| Proposition 5 | `proposition_5`, `proposition_5_equality` | Weak comparison and an example of equality for distinct laws. |

## Conventions and proof choices

- The dimension is a nonzero natural number. Densities are Borel representatives modulo equality almost everywhere. Invariance is under all orthogonal maps. The nonzero dimension supplies the nontrivial space needed by the underlying proofs.
- `positions` appends a step on the right, while `Green.steps` appends it on the left. Convolution commutativity proves they give the same occupation measure. Both start at the unit mass at zero. `Orders J K` means H(K)(S) ≤ H(J)(S) for every bounded Borel S. This condition is separate from a strict inequality of moments.
- `M` is a real integral. `StepLaw.finite` guards against the default value of an integral of a nonintegrable function. `finite_iff` equates integrability with finiteness of the extended moment. No claim equates two infinite means.
- In `Green.subcritical_tilts`, J is the base. In `Manuscript.theorem_1_ii`, it is J₂. The other two measures are J₁ and J₃. Each differs from J₂ by `Gains`. They differ from one another because their moments differ. `Gains` gives measure addition, avoiding any subtraction of infinite totals. Positivity is pointwise, with an explicit smooth, integrable function.
- The Newton kernel in the underlying proof omits a common scalar. The manuscript layer restores it using the area convention d times the volume of the unit ball. Reflection invariance changes the sign of the integration variable. The difference defining the shell defect is taken away from the origin.
- The real cosine transform agrees with the Fourier transform for symmetric laws. Local integrability of the reciprocal concerns its values almost everywhere. The value at frequency zero is immaterial. The endpoint assumption bounds every polynomial weight on the two densities and includes radial Schwartz probabilities. No derivative bounds on the endpoints are used.
- Section 4 uses a signed series in a weighted norm. Lean separates positive and negative terms, controls each by positive measures, and uses renewal minimality to prove the exact shift. Section 5 uses the sign of the negative prefactor. The formal construction chooses both tilt parameters strictly between zero and one. The endpoint p = 2 uses the parallelogram identity.
- The shell sets are a < ‖x‖ ≤ b with 0 ≤ a < b. Profiles are visit densities per unit volume away from the atom. Their values at zero do not affect volume integrals. The derivative claim concerns positive radii only.

## Reproduce

From the project directory containing lakefile.toml with Lean’s toolchain manager, Git, Bash, and network access for dependencies, run the following commands.

```bash
lake update
lake exe cache get
lake env bash verify.sh
```

The recorded run used the same script with locally prepared Lean and mathlib search paths. The script copies the three Lean files to a fresh directory, compiles the source, replays the safe declarations with Lean’s own kernel, and prints the declarations under review. Third-party dependencies and compiled objects are omitted.

`verification.txt` records the hashes, compiler, replay, definitions, signatures, and selected axiom checks. The 462 replayed declarations include 343 theorem entries counting generated auxiliaries. The seven exclusions are compiler functions for recursion or pattern matching. The dependency check covers every replayed declaration. It allows only `propext`, `Classical.choice`, and `Quot.sound`. Replay uses the same Lean kernel as compilation.
