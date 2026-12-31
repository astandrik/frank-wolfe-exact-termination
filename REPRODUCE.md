# Reproducing version 1.0.0

**Exact termination of Frank–Wolfe on polytopes** · Anton Standrik · [Scope](FORMAL.md) · [AI contributions](AI.md)

## Get a clean tree

Use the release file `frank-wolfe-exact-termination-1.0.0.zip`. Compare its SHA-256 with the value supplied separately by the distributor. Extract it, then enter `exact-termination/`. Run the checks there before adding other files.

The verifier compares **every file** with the inventory. Files such as `.git/config`, `.DS_Store` and build products are extra inputs. From a repository with the release tag, export its committed tree to a new directory for verification.

~~~sh
tree="$(mktemp -d)"
git archive --format=tar v1.0.0 | tar -xf - -C "$tree"
cd "$tree"
~~~

The Git export should have the same files. Git and hosting services can use different ZIP metadata. Compare the external digest only with the named release ZIP.

## Fast check without Lean

Use Python 3.9 or newer with assertions enabled. The commands use only the standard library and make no network requests.

~~~sh
python3 -IB -Werror checks/verify.py
python3 -IB -Werror checks/controls.py
~~~

The first command checks the inventory and stored evidence and repeats finite examples. The second tests the verifier on temporary copies with controlled changes. A zero exit status means these consistency checks passed. For the mathematical proof objects, continue with the fresh build.

## Fresh Lean build

The formal development targets [Lean 4.32.0-rc1](lean/lean-toolchain), revision `b4812ae53eea93439ad5dce5a5c26591c31cb697`. The [manifest](lean/lake-manifest.json) fixes [mathlib](https://github.com/leanprover-community/mathlib4/tree/a592298ec0fdbd7c1d2f1e14915b44441039fbfd) and its dependencies. Use Bash, Git, the Python interpreter above, and the corresponding Lean SDK with `lean`, `lake` and `leanchecker` in `bin/`. The software archive omits the external packages.

If you already have a matching Lake project, set `CACHED_LAKE_PROJECT` to its root, with clean Git checkouts in `.lake/packages/`. Set `LEAN_SYSROOT` to the SDK root. Otherwise prepare a **separate** copy first. With the pinned Lean toolchain active, the following preparation uses Lake's normal dependency fetching. It can require network access, time and substantial disk space on a machine with no caches. Keep the supplied manifest.

~~~sh
prep="$(mktemp -d)"
cp -R lean "$prep/project"
CACHED_LAKE_PROJECT="$prep/project"
LEAN_SYSROOT="$(cd "$CACHED_LAKE_PROJECT" && lean --print-prefix)"
(cd "$CACHED_LAKE_PROJECT" && lake build)
cmp lean/lake-manifest.json "$CACHED_LAKE_PROJECT/lake-manifest.json"
~~~

From the unmodified release tree, run

~~~sh
bash verify.sh "$CACHED_LAKE_PROJECT" "$LEAN_SYSROOT"
~~~

The verifier copies external packages, starts with no build products of this project and runs Lake, statement tests and kernel replays. The module checker can run silently for several minutes. Expect exit status zero and a final `PASS` line. The recorded verification used an existing pinned dependency cache on macOS. On macOS put `TMPDIR` on the same clone-capable filesystem as the cache for `cp -cR`. A regular copy on other systems can take considerably more space. The verification directory printed by the script keeps its logs.

[FORMAL.md](FORMAL.md) describes the relation between the 92 selected statements and the paper. [Run.json](evidence/Run.json) contains timings from the underlying proof build. Stored build logs come from the proof sources used here. They do not authenticate the distribution.

## Rebuild the PDF

With Tectonic 0.17.0 and its bundle cached, use the included vector figures. The comparison tests byte identity with the reference PDF under the same tool and bundle versions.

~~~sh
out="$(mktemp -d)"
SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1 tectonic --only-cached --untrusted --outdir "$out" exact-termination.tex
cmp "$out/exact-termination.pdf" exact-termination.pdf
~~~

## Redraw the figures separately

This optional step writes the illustration files. Use another clean copy. The rendering used ReportLab 4.4.9 and the SIL OFL 1.1 distribution of [PT Sans by ParaType](https://github.com/google/fonts/tree/8b3f056a2e9e6099dbc5d2dbb6c8209662178525/ofl/ptsans). Place the following unmodified files in one folder. The exact numerical checks are independent of fonts and rendering software.

| Font file | SHA-256 |
|---|---|
| [`PT_Sans-Web-Bold.ttf`](https://github.com/google/fonts/blob/8b3f056a2e9e6099dbc5d2dbb6c8209662178525/ofl/ptsans/PT_Sans-Web-Bold.ttf) | `3128bd5ecf01816e59a23d54c57a7a6b14615b07db53ff277c77376010265b05` |
| [`PT_Sans-Web-Italic.ttf`](https://github.com/google/fonts/blob/8b3f056a2e9e6099dbc5d2dbb6c8209662178525/ofl/ptsans/PT_Sans-Web-Italic.ttf) | `5a90fe2d0cd798700935240580bdcc12c0ffc9102c0c7163b3418e13bc21debd` |
| [`PT_Sans-Web-Regular.ttf`](https://github.com/google/fonts/blob/8b3f056a2e9e6099dbc5d2dbb6c8209662178525/ofl/ptsans/PT_Sans-Web-Regular.ttf) | `9cc831490532009bae2b3ce0d39c62adfc889060beb421593bfd9d2396d0f10a` |

Set `FW_PTFONT_DIR` to that directory or put the fonts in the working directory of the rendering copy. Run these commands at the root of the copy.

~~~sh
python3 -IB figs/times.py
python3 -IB figs/layers.py
~~~

The embedded font subsets retain their original terms. See [the font license](https://github.com/google/fonts/blob/8b3f056a2e9e6099dbc5d2dbb6c8209662178525/ofl/ptsans/OFL.txt) and [the component notice](NOTICE.txt).
