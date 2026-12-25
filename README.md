# A lower bound for autocorrelation constant 1a

**Akhtyamov's method could be generalized to 1.44001634.**

For the continuous [optimization constant 1a](https://teorth.github.io/optimizationproblems/constants/1a.html)
associated with [Erdős Problem #840](https://www.erdosproblems.com/840), the target is

$$C_{1a} \geq \frac{144001634}{100000000} = 1.44001634.$$

Here $C_{1a}$ is the supremum of all real $C$ such that every nonnegative
$f \in L^2(\mathbb R)$ satisfies

$$C\left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2
\leq \sup_{|t|\leq 1/2}\int_{\mathbb R} f(t-x)f(x)\,dx.$$

The product uses the same function twice. The result gives a lower bound.
It leaves the optimal constant open and makes no claim about a separate
discrete formulation or the current best bound.

## Proof and attribution

[Pavel Akhtyamov’s 1.44 proof](https://github.com/akhtyamovpavel/c1a-lower-bound-lean4/tree/484d09201b1568482a8f4b507d4e184e01f8b165)
supplies the normalization to a probability density, Fourier moment relaxation,
semidefinite program (SDP), Gram factors, endpoint minorants, period-two
extension, partition and original certificate data. Its reference theorem is
in [Cert1440/Main](C1aLowerBound/A1/Cert1440/Main.lean).

The increment is exactly $817/50000000$. The extension keeps the SDP and
the 52 boxes fixed. It changes the decay rates used to estimate the endpoint
minorants and bounds the extra cost when the convolution cap increases.
For 35 boxes a shifted moment estimate suffices. On the other 17 boxes
a retained Gram square with value $q^2$ and an auxiliary multiplier $u$
give $-q^2/\delta\leq -2uq+\delta u^2$ for the positive increment $\delta$.
The auxiliary multipliers involved additional numerical work.

The proof consumes integer data embedded directly in Lean. It decodes the
original certificate shards, combines coefficients and checks the resulting
identities and strict inequalities. Variable-width Kronecker packing checks
polynomial coefficients using an explicit bound to rule out carries.
Each leaf compares a lower endpoint estimate with a strictly smaller upper
estimate. The original tree combines all exclusions, and normalization
transfers the contradiction to the supremum. Replaying the proof requires
neither the numerical solver nor the Python generators.

## Source map

| Path | Role |
|---|---|
| C1aLowerBound/Defs.lean | Definition of Constant1a.C1a |
| C1aLowerBound/A1/ | Upstream analysis, verifiers and Cert1440 data |
| C1aLowerBound/Extension/ | Additional proofs and exact witnesses |
| Extension/Cell*, Rate*, Edge*, P2* | Endpoint and period-two estimates |
| Extension/Analytic*, Data*, Upper*, Close*, Margin* | Direct and integer-witness branches |
| Extension/Exclude001 through Exclude052 | Local contradictions |
| Extension/GlobalTree.lean and FinalBound.lean | Exhaustion and unconditional bound |
| C1aLowerBound.lean | Library entry point |
| Challenge.lean | Mathlib-only statement and definition for the comparator |
| Solution.lean | Exposes Constant1a.erdos840_lower_bound without importing Challenge |
| AxiomAudit.lean | Exact type, intermediate theorems, all 52 branches and final axioms |

Paths beginning with Extension/ are relative to C1aLowerBound/.
The two entry modules declare the same target in separate environments.
Do not import both into one Lean module.

## Build from a fresh checkout

Install Git, [elan](https://github.com/leanprover/elan) and the standard
Lean build prerequisites. On Linux with curl, install elan if needed.

```sh
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
. "$HOME/.elan/env"
```

Run from the directory containing lean-toolchain. Use the committed Lake
manifest. Mathlib v4.35.0-rc2 is pinned at
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. Avoid updating dependencies.

```sh
sha256sum -c SHA256SUMS.txt
elan toolchain install leanprover/lean4:v4.35.0-rc2
lake exe cache get
lake build
lake build C1aLowerBound Challenge Solution AxiomAudit
lake env lean Challenge.lean
lake env lean Solution.lean
lake env lean AxiomAudit.lean > axiom-audit.log
cat axiom-audit.log
```

The original theorem is
`Constant1a.c1a_ge_144001634_div_100000000`. The public comparator entry
has the same type, with no arguments or hypotheses.

```lean
Constant1a.erdos840_lower_bound : (144001634 / 100000000 : ℝ) ≤ Constant1a.C1a
```

The original [final audit](audit/original-final.txt) lists only
`propext`, `Classical.choice` and `Quot.sound`. The [leaf report](audit/original-branches.txt)
also predates the import migration. Check the new audit independently.
Every reported dependency must belong to that set. No additional axiom
or unproved placeholder is permitted.

## Comparator and current limitations

On Linux with bubblewrap and working user namespaces, run the pinned toolchain’s
comparator from the project root.

```sh
lake comparator --config=comparator.json
```

The [Palomar statement policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#24-dependencies)
allows a placeholder in the Challenge declaration. Challenge imports only
Mathlib and repeats the definition from C1aLowerBound/Defs.lean verbatim.
Its single `sorry` is confined to the target theorem. Solution and AxiomAudit
have no dependency on Challenge. The proof must pass the three-axiom check.

The original build preceded module migration. A fresh build, new axiom audit,
sandboxed comparison and independent kernel replay remain outstanding.

For a reproducibility run, unpack the source in another empty directory,
verify SHA256SUMS.txt, then repeat the above commands without copying .lake.
The manifest covers all distributed files except itself. Git metadata, caches
and temporary logs are excluded. Text files use LF.

## Credits and licensing

entropy directed the investigation and ran the original Lean builds.
OpenAI Codex assisted with the mathematical estimates, auxiliary witness
calculations, Lean implementation, debugging and packaging. No independent
human review or registry acceptance is claimed.

The repository’s [MIT license](LICENSE) covers original additions.
Akhtyamov’s code, certificates and adapted material retain their
[Apache-2.0 terms](LICENSE-Apache-2.0) and copyright notices.
The extension changes the cap estimates and the module paths.
