# hackingmath.ai · v0.17

Human-directed, ChatGPT-assisted mathematics, initiated and edited by Jeffrey Hoffmann. Papers 001 and 002 are open research drafts seeking independent review. General proofs and historical originality remain unresolved; exact finite certificates cover the stated ranges.

## Build

`content/papers/*/manuscript.md` is the canonical source (Markdown with LaTeX notation). `python typeset.py` regenerates standalone TeX and PDFs (Pandoc, XeLaTeX, DejaVu Serif and DejaVu Math TeX Gyre). `python build.py` builds the website into `dist/`. `python check_links.py` validates local links. Run `python prepare_launch.py --github-user jeffrey-hoffmann-jr --linkedin https://www.linkedin.com/in/jeffreyhoffmannjr/ --publish-ready` to build and copy to GitHub Pages `docs/` with CNAME. The v0.16 archives are immutable snapshots. The included `docs/` is already built; rebuilding is optional if deploying those files exactly.

Public review is through GitHub Issues. See LICENSES.md, DEPLOYMENT.md, and content/METHODOLOGY.md. No DNS or GitHub configuration changes are required for an already operating Pages deployment.
