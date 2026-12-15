# hackingmath.ai — personalized launch instructions

Prepared for Jeffrey Hoffmann, December 15, 2026. This package contains the v0.16 research drafts, code, and prebuilt static site. The owner approved the public identity and CC BY 4.0 / MIT licensing. It is configured for public indexing after deployment, not a private preview. Nothing has been uploaded, deployed, or changed in DNS by this package.

## Account setup (authenticated)

- GitHub account: `jeffrey-hoffmann-jr`
- Intended public repository: `https://github.com/jeffrey-hoffmann-jr/hackingmath.ai`
- LinkedIn: `https://www.linkedin.com/in/jeffreyhoffmannjr/`
- Domain: `hackingmath.ai` (Namecheap)
- Hosting: GitHub Pages from `main` branch, `/docs` folder. No Cloudflare account needed.

1. Sign in to GitHub and verify the domain at **personal account Settings → Pages → Add a domain**. Enter `hackingmath.ai`. GitHub will supply a unique DNS TXT record. In Namecheap, Domain List → Manage → Advanced DNS, add the exact host/value GitHub supplies (relative host without `.hackingmath.ai` where Namecheap expects relative names). Keep the verification record after clicking Verify. If the domain does not use Namecheap DNS, use its actual authoritative DNS provider. Preserve unrelated records.
2. Create an empty public repository called `hackingmath.ai` under `jeffrey-hoffmann-jr` (or inspect the existing repository before making changes; never overwrite unrelated history). Enable Issues. Review the package before uploading; uploading to a public repository is public disclosure. Upload the **contents** of this extracted ZIP, including hidden `.github/` and `docs/.nojekyll`, to `main`. There is no need to install Python or Pandoc for the initial deployment. `docs/` is the finished site. If using a local Git client, commit the files and push to the approved repository; do not include credentials.
3. In repository Settings → Pages, select Deploy from a branch, `main`, `/docs`, Save. Set the custom domain to `hackingmath.ai`. `docs/CNAME` already contains the domain. Confirm the GitHub issue submission link works and the mathematical-review template is visible. Do not submit a fake review.
4. In Namecheap Advanced DNS, after ownership verification and custom-domain configuration, add the following web records (values confirmed in GitHub Docs on preparation date):

| Type | Host | Value |
|---|---|---|
| A | @ | 185.199.108.153 |
| A | @ | 185.199.109.153 |
| A | @ | 185.199.110.153 |
| A | @ | 185.199.111.153 |
| CNAME | www | jeffrey-hoffmann-jr.github.io |

Replace conflicting parking/web records only; preserve mail, TXT verification, other service records. If apex AAAA records exist, assess and remove conflicting web AAAA records or configure the documented GitHub IPv6 targets. Do not use wildcard records or change nameservers unnecessarily. Recheck official instructions if the provider UI differs.
5. Once DNS and TLS provisioning are ready, enable Enforce HTTPS in repository Settings → Pages. Confirm the custom domain and www redirect, both paper PDFs, mobile layout, public review link and archive download. Check GitHub's deployment status. Do not describe the site as live until tests pass; if DNS or TLS is pending, report exactly what remains.

## Future updates

The `content/` folder is the source of the papers, disclosures, and reproduction files. `assets/` is the stylesheet; `build.py` and `prepare_launch.py` are the generators. For a future change, run `python prepare_launch.py --github-user jeffrey-hoffmann-jr --linkedin https://www.linkedin.com/in/jeffreyhoffmannjr/ --publish-ready` with Python 3 and Pandoc installed; it rebuilds and checks the site locally. Commit the changed `docs/` and corresponding sources. GitHub Pages redeploys on source-branch updates. Preserve published manuscript versions and keep research claims explicitly labeled open drafts.

## Official references

- https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/verifying-your-custom-domain-for-github-pages
- https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/managing-a-custom-domain-for-your-github-pages-site
- https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site

Never paste passwords, MFA codes, or API tokens in chat or repository files. The local build passed 160 local link checks and 55 release-file hash checks. External account access, repository existence, actual review channel and DNS/TLS remain unverified. Mathematical correctness and historical originality remain subject to external review.
