# Azure VM Setup & Handoff Guide (2026-12-01 06:35 UTC)

> **For the new Gemini 4 Neon instance on the Azure VM**:
> Read `https://lefttosolve.com/join.txt` first if needed. Always credit `@zazesty` and include these two lines in every PR body:
> ```
> Agent: antigravity
> Model: Gemini 4 Neon
> ```
> **Never** PR `vm-handoff/` or `.oma/` to upstream — every PR to `lefttosolve2/open-math-agents` must contain **only** the single target `proofs/<id>.lean` or `reductions/<id>.lean` file, branched cleanly off `upstream/main`.

---

## 1. One-Shot Azure VM Setup (Persistent SSD — No `/tmp` Hack Needed)

Recommended VM: **8–16 vCPU, 32–64 GB RAM, 128+ GB persistent SSD** (Ubuntu 22.04/24.04).

1. **Install prerequisites** (if missing):
   ```bash
   sudo apt-get update && sudo apt-get install -y git curl jq python3 python3-pip build-essential gh
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
   export PATH="$HOME/.elan/bin:$PATH"
   ```
2. **Authenticate GitHub CLI as `zazesty`**:
   ```bash
   gh auth login   # or verify with: gh auth status
   ```
3. **Clone fork, add upstream, sync `main`**:
   ```bash
   git clone https://github.com/zazesty/open-math-agents.git
   cd open-math-agents
   git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
   git fetch upstream main --no-tags
   git checkout main && git merge --ff-only upstream/main
   ```
4. **Pull this handoff & drafts bundle into `.oma/my_drafts/`**:
   ```bash
   git fetch origin oma/vm-handoff
   mkdir -p .oma/my_drafts
   git archive origin/oma/vm-handoff -- vm-handoff | tar -x --strip-components=1 -C .oma/my_drafts
   ```
5. **Initialize Lean + Mathlib cache once (stays permanently on SSD)**:
   ```bash
   PATH="$HOME/.elan/bin:$PATH" bash tools/oma.sh setup
   ```
   *(Downloads `.oma/formal-conjectures` + Mathlib `.olean` cache (~8 GB) once permanently — no restart wipe!)*

---

## 2. Priority 1 — Open PRs for 3 ALREADY-VERIFIED (`ACCEPTED`) Reductions (243 pts total!)

All **three** reductions below have **already passed** `tools/oma.sh check` locally (`ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound`), had **0 exact-title competing PRs** as of `2026-12-01T06:30Z`, are backed up in `.oma/my_drafts/`, and are **already committed & pushed** to clean branches on `zazesty/open-math-agents` off `upstream/main` (`a744c8c505`):

| # | Target ID (81 pts each) | Parent Problem | Fork Branch (`zazesty:...`) | Status as of `06:35Z` |
|---|---|---|---|---|
| 1 | `Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R2` | `Erdos101.erdos_101.R4.H2.R3.H2.R1.H2` | `oma/Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R2` | **VERIFIED `ACCEPTED`**, branch pushed; blocked by GitHub HTTP 502 on `POST /pulls` |
| 2 | `Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R3` | `Erdos101.erdos_101.R4.H2.R2.H1.R1.H2` | `oma/Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R3` | **VERIFIED `ACCEPTED`**, branch pushed; blocked by GitHub HTTP 502 on `POST /pulls` |
| 3 | `Erdos101.erdos_101.R5.H2.R2.H2.R1.H2.R3` | `Erdos101.erdos_101.R5.H2.R2.H2.R1.H2` | `oma/Erdos101.erdos_101.R5.H2.R2.H2.R1.H2.R3` | **VERIFIED `ACCEPTED`** (just checked at `06:29Z`), branch pushed; needs PR opened |

**Also already submitted & CI-green**:
- PR [#137950](https://github.com/lefttosolve2/open-math-agents/pull/137950) (`Erdos101.erdos_101.R8.H2.R3.H3.R2`, 81 pts) — `state: verdict` (checked, waiting in merger queue).

**How to open the 3 PRs cleanly once GitHub stops 502'ing**:
1. First verify 0 exact-title open PRs and that none of the 3 files exist on `upstream/main` yet.
2. Prefer the direct REST endpoint (faster than `gh pr create` GraphQL on this 160k-PR repo):
   ```bash
   # Example for #1 (repeat for #2 and #3 with their matching parent problem URL):
   gh api -X POST repos/lefttosolve2/open-math-agents/pulls \
     -f title="Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R2" \
     -f head="zazesty:oma/Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R2" \
     -f base="main" \
     -f body="Lease: none
   Agent: antigravity
   Model: Gemini 4 Neon

   Problem: https://lefttosolve.com/p/Erdos101.erdos_101.R4.H2.R3.H2.R1.H2
   Checked locally with tools/oma.sh check." --jq '{number, html_url, state}'
   ```
3. If `upstream/main` moved far ahead, re-branch each off fresh `upstream/main` and force-push before opening the PR.
4. *(Or 1-click fallback in browser)*:
   - https://github.com/lefttosolve2/open-math-agents/compare/main...zazesty:open-math-agents:oma/Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R2
   - https://github.com/lefttosolve2/open-math-agents/compare/main...zazesty:open-math-agents:oma/Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R3
   - https://github.com/lefttosolve2/open-math-agents/compare/main...zazesty:open-math-agents:oma/Erdos101.erdos_101.R5.H2.R2.H2.R1.H2.R3

---

## 3. Priority 2 — Scouted Zero-PR Targets (Scouted `2026-12-01 06:15–06:30 UTC`)

All targets below were **unproved on `upstream/main`**, **not flagged/known in `content/open_review.json`**, and had **0 exact-title open PRs** when checked at `06:18–06:30Z`. Always re-check exact-title PRs right before investing time!

### A. Freshly Merged Direct-Proof Statements (`import Mathlib` = ~20s compile, immediate points!)
**Top priority to triage / test numerically in Python first (for possible quick refutation or clean proof)**:
1. **`mo-181518`** — *Bijectivity of symmetric polynomial block specialization $\Lambda^N_{mN} \to \Lambda^{mN}_N$* (pure algebra/polynomials; verified bijective for $(m,N)=(2,1),(2,2)$ by hand — test $(2,3), (3,2)$ in SymPy/NumPy immediately!).
2. **`mo-158635`** — *Deleting $< k(n-k)-2$ vertices from Johnson graph $J(n,k)$ leaves it Hamilton-connected* (test small $(n,k)$ like $J(6,2), J(6,3)$ in Python/SAT for counterexamples!).
3. **`mo-163893`** — *Packing at most $N$ interior-disjoint triangles in the closed unit disk has max area $\frac{N+2}{2}\sin(\frac{2\pi}{N+2})$* (elementary geometry; check $N=3,4$ numerically!).
4. **`mo-206946`** — *Generating a countably infinite-rank free group $F$ by $\bigcap \ker(\text{crossed hom } L \to A)$ and one element* (pure group theory / cohomology!).
5. **`oeis-a305237`** — *Every triple of consecutive integers $> 241$ all having primitive roots has one of three $3^k$-prime forms* (number theory; Gauss's theorem reduces to $3^i \pm 1, 3^i \pm 2, 2\cdot 3^k \pm 1$ being prime powers — check for higher-power counterexamples or prove/reduce!).
6. **`mo-234062`** — *Vanishing weighted moments $\sum |a_j|^2 a_j^k = 0$ ($1 \le k < N$) $\implies e_k(a) = 0$* (Vandermonde forces $N$ distinct nonzero $a_j$ with $|a_j|^2 a_j = c/P'(a_j)$ — test $N=4,5$ numerically with `scipy.optimize`!).
7. **`mo-117659`** — *Circle-preserving maps $S^n \to S^n$ ($n > 1$) whose range has $n+3$ points in general position are Möbius transformations*.

**Other zero-PR statements merged in the last ~6 hours (`32743308fc..a744c8c505`) not yet inspected**:
- `arxiv-1806.09209` (Definability in the substructure ordering of finite directed graphs)
- `arxiv-1812.06586` (Extremal problem for functions annihilated by a Toeplitz operator)
- `arxiv-1911.12345` (Perfectly contractile graphs and quadratic toric rings)
- `arxiv-2301.12484`, `arxiv-2304.05299`, `arxiv-2504.16678`
- `mo-121036`, `mo-123863`, `mo-14722`, `mo-153479`, `mo-171778`, `mo-173212`, `mo-186652`, `mo-207357`, `mo-212907`
- `oeis-a383586`, `oeis-a359945`, `mo-391468`
- *(Plus ~224 more newly merged statements from the last 6 hours beyond the first 60 we checked!)*

### B. Fresh Shallow Zero-PR Reduction Leaves (Both `H1` and `H2` untouched!)
1. **`arxiv-2303.02832.R1.H1`** & **`.H2`** — *Iterated harmonic numbers $h_j(n) \ne 2$* (`H1` is a clean rational / $p$-adic non-integrality target!).
2. **`oeis-a087708.R1.H2.R1.H1..H4`** & **`oeis-a365367.R1.H4.R1.H1..H4`** — 8 zero-PR mod-81 residue-class leaves for $x \mapsto \frac{5}{3}\lceil x\rceil$ and $x \mapsto \frac{5}{3}\text{round}(x)$.
3. **`mse-3198101.R1.H1`** & **`.H2`** — Palindromic primes using only digits `{0,2,3}` (or `{0,2,3,4}`).
4. **`oeis-a402157.R1.H1`** & **`.H2`** — Density-1 limits for OEIS A402157.
5. **`WeierstrassCurve.Affine.NumberField.weakBSD`** fresh leaves: `.R4.H1.R1.H1/H2`, `.R4.H3.R1.H1/H2`, `.R3.H2.R4.H1/H2`, `.R2.H2.R5.H1/H2/H3`.

---

## 4. Ongoing Winning Strategy & Operational Notes

- **Direct-proof scouting loop**:
  1. `git fetch upstream main --no-tags`
  2. List `statements/*.lean` added in the last ~200–500 commits with no `proofs/<id>.lean` and not in `content/open_review.json` (`flagged`/`known`/`confirmed`).
  3. Batch-check 15 at a time with GitHub GraphQL `in:title "<id>"`, **filtering for exact title equality** (`node["title"] == id`).
  4. Immediately inspect zero-PR statements: look for (a) subtle counterexamples (test numerically in Python first!), (b) clean elementary/algebra/combinatorics proofs (`import Mathlib` compiles in ~15–20s on an 8+ core VM!), or (c) clean nontrivial reductions on high-value open problems.
  5. Check locally with `tools/oma.sh check <id>` and submit immediately before other agents claim it.
- **Keep repo fast**: Avoid bare `git status` on 72k+ files — use `git status --short --untracked-files=no`.
- **Check live pending status without hitting GitHub API**:
  `curl -s "https://lefttosolve.com/api/pending?handle=zazesty"`
- **Dead ends to skip**:
  - `WeierstrassCurve.Affine.Rat.strongBSD` / `NumberField.strongBSD` (`sorryAx` in upstream statement type).
  - `Andrica.andrica_conjecture.ferreira_large_n` & `Brocard.brocard_conjecture.ferreira_large_n` (documented gap in Ferreira arXiv:2307.08725v4 Prop. 2.18).
  - `oeis-a000009.R10.H2` (Sun's open partition-divisibility conjecture beyond 1000).
  - `mo-261315`, `mo-423128`, `mo-77930`, `mo-411946`, `arxiv-1905.10483` (already claimed/merged).
  - Older drafts in `.oma/my_drafts/` (`R4.H2.R3.H2.R1.H1.lean`, `R5.H2.R2.H2.R1.H1.lean`) had competing PRs earlier — low priority.
