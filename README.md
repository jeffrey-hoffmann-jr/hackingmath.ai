# hackingmath.ai · Paper 001 v0.19 / Paper 002 v0.20

Human-directed, ChatGPT-assisted mathematics, initiated and edited by Jeffrey Hoffmann. Papers 001 and 002 are open research drafts seeking independent review. Paper 001’s main unrestricted APN classification is machine-verified in Lean as of December 16, 2026; see [formal verification](formal/README.md) and [website evidence](https://hackingmath.ai/papers/001/verification/). Paper 002’s [Theorems 1–3](https://hackingmath.ai/papers/002/verification/) have a separate Lean proof, including a finite proof independent of Hypothesis Q. Paper 001’s dimension and counting corollaries remain outside its certificate. Independent review and historical originality remain open.

## Build

`content/papers/*/manuscript.md` is the canonical source (Markdown with LaTeX notation). `python typeset.py` regenerates standalone TeX and PDFs (Pandoc, XeLaTeX, DejaVu Serif and DejaVu Math TeX Gyre). `python build.py` builds the website into `dist/`. `python check_links.py` validates local links. Run `python prepare_launch.py --github-user jeffrey-hoffmann-jr --linkedin https://www.linkedin.com/in/jeffreyhoffmannjr/ --publish-ready` to build and copy to GitHub Pages `docs/` with CNAME. The v0.16 and v0.17 archives are immutable snapshots. Paper 001 v0.19 is an editorial verification update with separate versioned manuscript downloads; Paper 002 v0.20 documents the formal results and keeps the v0.17 computational data. The included `docs/` is already built; rebuilding is optional if deploying those files exactly.

Public review is through GitHub Issues. See LICENSES.md, DEPLOYMENT.md, and content/METHODOLOGY.md. No DNS or GitHub configuration changes are required for an already operating Pages deployment.
