# Exact termination of Frank–Wolfe on polytopes

[Preprint](https://www.alphaxiv.org/abs/2612.frank-wolfe-exact-termination) · [Article DOI](https://doi.org/10.83249/mfh3-9n35) · [Code](https://github.com/astandrik/frank-wolfe-exact-termination) · [v1.0.0](https://github.com/astandrik/frank-wolfe-exact-termination/releases/tag/v1.0.0) · [Release commit](https://github.com/astandrik/frank-wolfe-exact-termination/commit/ff509e476c981a0ceb7e58ae71e3db4d7449e2ac) · [Software DOI](https://doi.org/10.5281/zenodo.25835248) · [All versions](https://doi.org/10.5281/zenodo.25835247)

**Anton Standrik** · [ORCID 0009-0004-3091-4951](https://orcid.org/0009-0004-3091-4951) · Preprint v1, 31 December 2026 · Software 1.0.0

[Read the paper](exact-termination.pdf) · [Edit the LaTeX](exact-termination.tex) · [Lean entry point](lean/ExactTermination.lean) · [Formal scope](FORMAL.md) · [Fresh verification](verify.sh)

## The question

Fix the objective and the polytope. The oracle selects one minimizing vertex, and line search is exact on the closed segment. The first hitting time is the first visit to the true minimizer. A cutoff for all **finite** first times allows a run to miss the target forever. Conversely, if every run hits, the first times can still be unbounded.

In the squared-norm problem every run terminates exactly when the minimizer is a vertex or the hull lies on a line. At a nonvertex minimizer two successive vertices determine a finite list of possible penultimate states. At a vertex strong convexity gives a logarithmic time bound in the reciprocal starting distance. The fixed tetrahedron in Section 3 attains this order along a sequence of interior starts with unique oracle choices before the first hit. For a smooth strongly convex objective with a **minimizing vertex**, absence of a common time bound forces the supremum of the relative error at each fixed index to be one. The supremum ranges over all nonoptimal starts and admissible choices. For a smooth convex function on a polygon a unique vertex minimizer always admits a common time bound. The strictly convex quartic in Section 7 shows why stronger curvature matters in higher dimension.

## What is included

- Two original vector illustrations, their sources, the 42 exact-time checks and the enclosures for the four curves in Figure 1.
- Fifteen Lean modules with a pinned Lake configuration. The modules [LocalRays](lean/LocalRays.lean), [Relative](lean/Relative.lean) and [PlanarOrder](lean/PlanarOrder.lean) give the classification, the uniform relative criterion and the extension of the planar theorem to smooth convex objectives. [BlockRates](lean/BlockRates.lean) applies the relative criterion to the fixed tetrahedron and proves the least upper bound statement. The development needs only the declared Lean dependencies.
- [Sixteen external type tests](checks/Contracts.lean), [declared targets](checks/targets.txt), [a declaration index](checks/declarations.json) and [the dependency replay](evidence/Replay.log). There are 92 named targets, 54 checked proof paths and 28,308 declarations in their combined transitive closure. This last count includes imported material.
- Exact calculations for the [full-step counterexample](checks/full_step.py) and the [tied choices](checks/tie.py) using rational arithmetic.

[Reproduce the results](REPRODUCE.md) · [AI contributions](AI.md) · [Cite the software](CITATION.cff) · [Licenses by component](NOTICE.txt)

The original software is available under the [MIT License](LICENSE). The original paper, figures and explanatory text use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [NOTICE.txt](NOTICE.txt) for the scope of each license.

Run the checks in a clean extraction of the versioned ZIP. A Git checkout contains extra files. The [reproduction guide](REPRODUCE.md) explains how to export the tagged tree safely.

## Reproduction

Run from a clean extraction. The offline mode needs Python 3.9 or later with assertions enabled and no additional packages.

~~~sh
python3 -IB -Werror checks/verify.py
python3 -IB -Werror checks/controls.py
~~~

The first command checks the complete file inventory, the scoped declaration names and source slices, exit codes, input and record digests, and fresh exact numerical calculations. A stored receipt cannot authenticate itself. Changes to both a file and its recorded digest must be ruled out by a trusted copy or by the **archive hash obtained separately**. The second command checks the original and isolated copies with deliberate changes to statements, proof records, the inventory and the manuscript. Neither command compiles Lean.

For a new proof check, use a prepared Lake project containing the pinned Git dependencies in `.lake/packages`, and the root of the Lean 4.32.0-rc1 toolchain. The SDK revision is `b4812ae53eea93439ad5dce5a5c26591c31cb697` and the mathlib revision is `a592298ec0fdbd7c1d2f1e14915b44441039fbfd`. The two arguments below are local directory paths.

~~~sh
bash verify.sh "$CACHED_LAKE_PROJECT" "$LEAN_SYSROOT"
~~~

The script creates a separate temporary project, copies the third-party library checkouts and their compatible caches, starts with no project build products, runs Lake twice including the no-build test, checks signatures and axioms, replays the named theorems and their dependencies in an empty kernel environment and runs the SDK module checker. On macOS the copy uses `cp -cR`. Choose a clone-capable volume shared with the cache for `TMPDIR`. The work directory remains available after verification. These are checks by the pinned Lean kernel, with no separate proof system involved.

To typeset the paper without changing the stored PDF, use Tectonic 0.17.0 with a populated bundle cache and a separate output directory.

~~~sh
out="$(mktemp -d)"
SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1 tectonic --only-cached --untrusted --outdir "$out" exact-termination.tex
cmp "$out/exact-termination.pdf" exact-termination.pdf
~~~

The PDF includes the vector figures as supplied. No rendering software for the figures is needed to compile the paper. The [reproduction guide](REPRODUCE.md) lists the font files and commands for redrawing [Figure 1](figs/times.py) and [Figure 2](figs/layers.py) in a separate copy.

The scripts and saved records are evidence for the scope set out in [FORMAL.md](FORMAL.md). Computational verification does not decide priority, editorial suitability or authorship.


## Related paper

The companion paper *Algebraic degrees and exact hitting times of Frank–Wolfe on rectangles* asks which inputs realize a given time. The present archive builds independently of that project.
