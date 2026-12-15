# AI-assisted research methodology

**hackingmath.ai · disclosure for public review · 15 December 2026**

The purpose of this site is to make AI-assisted mathematical investigation inspectable, reproducible and correctable. The first two manuscripts grew out of a human-directed exploration of how observations can fail to determine mathematical structure. They are open research drafts, not peer-reviewed publications.

## Contributions and accountability

The human initiator provided the initial question, research direction, repeated instructions to continue or narrow the investigation, and papers for comparison with prior work. ChatGPT generated much of the mathematical exploration, conjectures, proof drafts, computational experiments, software, literature synthesis, and manuscript language. It also performed internal adversarial checks and reran the software. Different implementations produced agreeing finite results, but they were developed in the same AI-assisted workflow. They do not constitute independent external verification. No human expert endorsement, formal proof certification, or journal acceptance is asserted.

Jeffrey Hoffmann is the human project initiator and editor of hackingmath.ai. He approved the public identity and the use of CC BY 4.0 for original research and site text and MIT for original code, to the extent rights are held. The public feedback channel is planned as GitHub Issues. AI assistance should be disclosed in each manuscript; the model should not be represented as an accountable human coauthor. Do not claim that the human independently checked the proofs unless that has actually happened. Public feedback can inform corrections but does not retroactively validate the original draft.

## Research workflow

1. Formulate a precise mathematical question and specify the equivalence relation and observation model.
2. Construct examples, try to falsify hypotheses, and distinguish numerical evidence from general claims.
3. Use exact finite-field arithmetic and binary linear algebra. Publish code, input data, outputs, field moduli, coordinate conventions, and reproducibility commands.
4. Derive general arguments. Identify critical lemmas and make assumptions explicit. Test finite counterexamples and use SMT for narrowly specified arithmetic statements where appropriate.
5. Check prior literature and credit established results. Treat absence of an identified precedent as an incomplete literature search, not proof of originality.
6. Preserve public versions, publish corrections, and invite independent criticism from visitors.

## Evidence and status labels

- **Established result:** credited to external literature or a standard result explicitly derived.
- **Proof proposed:** a complete written argument is offered for scrutiny; external validation remains outstanding.
- **Finite computational certificate:** a specified dimension range and exact verified certificate, not an extrapolation to arbitrary dimension.
- **Symbolic arithmetic check:** an encoded statement has been checked by a solver. This does not certify the correctness or completeness of the mathematical translation.
- **Independent review received:** use only when actual external feedback can be linked and its scope identified; not synonymous with peer review.
- **Corrected / withdrawn:** preserve the superseded version and record the reason, impact and replacement.

## What the current release does and does not establish

Both papers contain proposed general proofs. Paper 002's universal results depend on the quadratic classification in 001, not its unrestricted-degree extension. Separate exact finite certificates establish both classifications in dimensions 7–12, subject to the elementary finite-rank reasoning given in the manuscripts. The number of aggregate signed queries is not a measure of their computational evaluation cost. No new APN construction, cryptographic security guarantee, or connection to the Riemann hypothesis or ABC conjecture is asserted. General originality, external mathematical review and formal proof-assistant verification remain unresolved.

## Public review and versioning

Keep stable paper numbers (001, 002, ...). Each manuscript page should identify its version, date, theorem status, dependency, code archive and review channel. Invite counterexamples, proof corrections, prior-art references and independent reproductions. Record feedback accurately and distinguish reproduction from proof review. Obtain permission before publishing reviewer-identifying details. Maintain a changelog with corrections and the specific claims affected; never silently overwrite a released version. The private historical research record is separate from the public manuscripts; do not publish whole conversations or third-party PDFs indiscriminately.
