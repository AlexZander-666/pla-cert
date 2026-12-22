# Novelty / prior-art audit (bounded)

Date of search: 2026-12-22 UTC (round 1 before the pilot; round 2 after the
core development, same day). Scope: bounded keyword queries, not an exhaustive
survey. Question: has the minimum-segment piecewise-linear (PLA) approximation
problem with vertices restricted to sample points (vertical tolerance `ε`), or
the lower-bound "distance potential" certificate format, been formalized in
Lean / Isabelle / Coq or published with a machine-checked certificate?

## Round 1 channels (pilot, 2026-12-22 UTC)

1. **Local Mathlib** (mathlib repository at rev
   `0df444a360eaa60ab8c11dca51a86af692955474`): keyword grep over `Mathlib/`
   for `piecewise linear`, `polyline`, `polygonal chain`, `minimum link`.
   No polyline / minimum-link development; generic DAG path material exists
   (`Mathlib/Combinatorics/SimpleGraph/Paths.lean`, `Acyclic.lean`). The
   project defines its own `DagPath`/`Chain` structures and does not directly
   use the path lemmas of those modules, but `lean/PlaCert/Basic.lean` starts
   with `import Mathlib`, so both modules are loaded indirectly into the module
   environment.
2. **arXiv API**: `"minimum-link path"` (9 hits), `"polygonal approximation"
   AND "dynamic programming"` (2), `"minimum link path" AND formal` (0),
   `"piecewise linear approximation" AND formalization` (7, numerical/ML).
3. **OpenAlex API**: spot checks `"minimum-link path"`, `"piecewise linear
   approximation minimum number of segments"`.
4. Classical literature recall: segmented approximation (Bellman 1961),
   Imai–Iri (1988), Hakimi–Schmeichel (1991), minimum-link path literature;
   shortest-path potential is the standard Bellman–Ford / DAG dual.

## Round 2 channels (2026-12-22 UTC, ~06:50–07:05)

1. **Local Mathlib re-run** with
   `minimum[- ]link|polyline|polygonal chain|piecewise.?linear`
   (case-insensitive, `Mathlib/**/*.lean`):
   zero files match `minimum link`, `polyline`, `polygonal chain`. `piecewise`
   matches only generic function definitions (`Finsupp.Basic`, `Finset.Piecewise`,
   `Probability.Kernel`, `Topology.OpenPartialHomeomorph`, `MeasureTheory`),
   not a polyline / feasible-segment notion.
2. **arXiv API** (`https://export.arxiv.org/api/query`, five queries):
   - `all:"minimum-link path"` — 9 hits, e.g. "Minimum-Link Paths Revisited"
     (1302.3091), "On the complexity of minimum-link path problems" (1603.06972),
     "Single-Point Visibility Constraint Minimum Link Paths in Simple Polygons"
     (2003.12778). None is a proof-assistant formalization.
   - `all:"polyline simplification"` — 5 hits ("Polyline Simplification has
     Cubic Complexity" 1810.00621, "On Optimal Polyline Simplification …"
     1803.03550, …). None formal.
   - `all:"piecewise linear approximation" AND all:"proof assistant"` — 0.
   - `all:"piecewise linear" AND all:"Lean"` — 5 hits: "The Anatomy of
     Piecewise-Linear Learned Indexes" (2611.32049), "Two hidden layer
     suffice: the caterpillar net", "Undecidability of stationarity for signed
     ReLU Hawkes processes", "Coercive at the equilibrium, monotone nowhere",
     "Dynamic-USP". None treats minimum-segment approximation certificates.
   - `all:"minimum link path"` — 9 hits (same family as above).
3. **GitHub repository search API** (unauthenticated, 14 queries total: one
   broad initial query `minimum-link path lean OR isabelle OR coq` giving 42
   mostly unrelated hits, then the 13 targeted queries below, all using
   `in:name,description` for the quoted phrases):
   - `"minimum-link path"` — 1 repo (`angelikigkavardina/minimum_link_path_above_obstacles`,
     Python); `"minimum link path"` — 1 (same).
   - `"polyline simplification"` — 49 (simplify-js and ports, `psimpl`, …).
   - `"piecewise linear approximation"` — 34 (`LICO-labs/PiecewiseLinApprox.jl`,
     trend-filtering code, …); none a proof assistant development.
   - `minimum-link path lean` — 0; `polyline simplification lean` — 0.
   - `"piecewise linear" lean` — 4: `contract-lean-hinge-exact` (hinge-sum
     slopes over Int), `cylindrical2002/PLAStochastic` (Lean 4 formalization
     of "The Anatomy of Piecewise-Linear Learned Indexes" — learned-index
     theory; README read, no minimum-segment approximation certificate),
     `AI-Guiders/scientific-papers`, `ppadfoot/takagi-real-bases`. None is
     the problem at hand.
   - `"piecewise linear" coq` — 0; `"piecewise linear" isabelle` — 0;
     `polyline coq` — 0; `polyline isabelle` — 0; `minimum-link path coq` — 0;
     `minimum link path isabelle` — 0.
4. **Isabelle AFP** (`https://isa-afp.org/`, full entry index page: 482,228
   bytes HTML, 3,044 links, 2026-12-22): keyword counts over the index:
   `piecewise` 0, `polyline` 0, `minimum-link` 0, `minimum link` 0,
   `linear approximation` 0; `polygonal` 2 (only *Polygonal Number Theorem*),
   `simplification` 2 (only *Conditional Simplification*). The site search URL
   returned 404; the index titles were used instead. No matching entry.
5. **OpenAlex API** (three queries, 2026-12-22):
   - `"minimum-link path"` — 1,589,660 broad matches; top hits: "Minimum-link
     paths revisited" (2014, DOI 10.1016/j.comgeo.2013.12.005), "Minimum-link
     paths among obstacles in the plane" (1992, DOI 10.1007/bf01758855),
     "Minimum link paths in polygons and related problems" (1987).
   - `"minimum number of segments piecewise linear approximation"` — 44,521
     broad; top: "Piecewise linear approximation with minimum number of linear
     segments and minimum error" (2023, DOI 10.1016/j.ejor.2023.11.017),
     "On the number of segments needed in a piecewise linear approximation"
     (2010, DOI 10.1016/j.cam.2009.12.035), "Optimal piecewise linear
     approximation of digitized curves" (2002, DOI 10.1109/icdsp.1997.628552).
   - `"polyline simplification"` — 12,299 broad; top: "Polyline Simplification
     has Cubic Complexity" (2021, DOI 10.20382/jocg.v11i2a5), …
   None is a proof-assistant formalization.

## Not covered

- `grep.app` API returned HTTP 429 (Vercel checkpoint) at query time.
- GitHub code search requires authentication; only repository search was used.
- Isabelle AFP full entry texts were not downloaded (entry-index titles only).
- Coq opam package index was not searched directly (only GitHub repo search).
- Google Scholar / zbMATH full-text queries were not performed; book/journal
  references above rest on OpenAlex top hits and recall.
- Therefore the "no prior formalization found" statement is bounded by the
  channels listed. It is a novelty statement for the artifact, not a claim of
  research-level originality of the underlying combinatorial argument.

## What is new here, and what is not

- **Not new:** the problem, the O(n³) DP/feasibility computation, the shortest
  path distance as a lower-bound potential, the minimum-link-path literature.
- **Offered as new artifact (machine-checked, Lean 4):**
  1. bijection `Approx ≃ DagPath` preserving the number of segments;
  2. soundness of the explicit certificate format (`certificate_sound`);
  3. completeness of the format (`certificate_exists`,
     `isOpt_iff_cert_and_approx`);
  4. slope-interval characterization of feasible segments backing the O(n²)
     exact tooling (`feas_iff_slope_bounds`, `feas_iff_sup'_inf'`);
  5. a machine-checked counterexample showing the "take the farthest feasible
     next vertex" greedy rule is not optimal (`gr_greedy_fails`);
  6. an independent exact-rational checker, solver, exhaustive and randomized
     cross-checks, and negative tests.

No prior proof-assistant formalization of this certificate format was found in
the channels searched on 2026-12-22 UTC.
