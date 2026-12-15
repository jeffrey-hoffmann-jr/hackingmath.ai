from pathlib import Path
from html import escape
import json, subprocess, shutil, re, os, zipfile, hashlib
root=Path(__file__).resolve().parent
out=root/'dist'; src=root/'content'; cfg=json.loads((root/'site.json').read_text())
if cfg['public_release'] and not all(cfg[x] for x in ['byline','review_url','license','linkedin_url']): raise SystemExit('Public release requires approved byline, review URL, license.')
if out.exists(): shutil.rmtree(out)
out.mkdir(); shutil.copytree(root/'assets',out/'assets')
release='v0.16'
titles={'001':'Scalar switching of the Gold cube','002':'Exact correlation fibers and optimal certificates for projected Gold lifts'}
summary={'001':'Which Boolean modifications of the Gold cube preserve its optimal differential property? A proposed complete classification of direct scalar switches.','002':'How much can exact parallelogram correlations reveal about a hidden Boolean function? A proposed exact fiber and minimum observation count.'}
nav=[('Papers','index.html'),('Methodology','methodology/index.html'),('Review','review/index.html'),('About','about/index.html')]
def md(s):
 return subprocess.run(['pandoc','-f','markdown+tex_math_dollars','-t','html5','--mathml','--wrap=none'],input=s,text=True,capture_output=True,check=True).stdout
def rel(target, page): return os.path.relpath(target, str(Path(page).parent))
def write(page,title,body,active='',reading=False):
 link=lambda target: escape(rel(target,page),quote=True)
 menu=''.join(f'<a href="{link(p)}"'+(' aria-current="page"' if n==active else '')+f'>{n}</a>' for n,p in nav)
 html=f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="description" content="Open AI-assisted mathematical research and reproducibility."><title>{escape(title)} | hackingmath.ai</title><link rel="stylesheet" href="{link('assets/site.css')}">'''+('' if cfg['public_release'] else '<meta name="robots" content="noindex,nofollow">')+f'''</head><body><a class="skip" href="#main">Skip to content</a><div class="shell"><header><a class="brand" href="{link('index.html')}">hackingmath.ai</a><nav aria-label="Main">{menu}</nav></header><main id="main" class="{'reading' if reading else ''}">{body}</main><footer><span>hackingmath.ai · Open research drafts</span><span><a href="{link('originality/index.html')}">Prior art</a> · <a href="{link('licenses/index.html')}">Licensing</a> · <a href="{link('versions/index.html')}">Versions</a></span></footer></div></body></html>'''
 dest=out/page;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(html)
def a(page,target,label):return f'<a href="{escape(rel(target,page),quote=True)}">{escape(label)}</a>'
def content_page(page,filename,title,active=''):
 write(page,title,md((src/filename).read_text()),active,True)
# Public payload: use only the curated release, not raw chats or third-party PDFs.
shutil.copytree(src,out/'downloads'/'v0.16')
# Refresh the downloaded release checksums for the supplemental originality audit.
folder=out/'downloads'/'v0.16'
(folder/'SHA256SUMS.txt').write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(folder)}\n' for p in sorted(folder.rglob('*')) if p.is_file() and p.name!='SHA256SUMS.txt'))
with zipfile.ZipFile(out/'downloads'/'hackingmath-research-v0.16.zip','w',zipfile.ZIP_DEFLATED) as z:
 for p in sorted(folder.rglob('*')):
  if p.is_file():z.write(p,p.relative_to(folder))
page='index.html'
body='<p class="eyebrow">Independent research · Open to criticism</p><h1>Exploring mathematics<br>through artificial intelligence.</h1><p class="lede">An open collection of mathematical investigations, proposed proofs, and reproducible experiments. Read the work, test the arguments, and help correct what we get wrong.</p><p class="notice">The papers are research drafts, not peer-reviewed publications. Historical originality and independent mathematical validation remain unresolved.</p><h2 class="section-label">Research papers</h2>'
for num,title in titles.items():
 body+=f'<article class="paper-row"><div class="number">{num}</div><div><p class="meta">Open draft · {release} · 15 December 2026</p><h3>{a(page,f"papers/{num}/index.html",title)}</h3><p>{escape(summary[num])}</p><div class="links">{a(page,f"papers/{num}/index.html","Read paper →")} {a(page,f"downloads/v0.16/papers/{num}/manuscript.pdf","PDF")} {a(page,"review/index.html","Review")}</div></div></article>'
body+='<p class="small">Exact finite certificates: input dimensions 7–12. General proofs are proposed; Paper 002 depends on the quadratic classification in Paper 001.</p>'
write(page,'Papers',body,'Papers')
for num,title in titles.items():
 page=f'papers/{num}/index.html'; p=src/'papers'/num
 overview=(p/'overview.md').read_text().split('\n',1)[1]
 body=f'<p class="eyebrow">Paper {num} / {release}</p><h1>{escape(title)}</h1><p class="status">Open research draft</p>'
 if cfg['byline']:body+=f'<p class="meta">{escape(cfg["byline"])} · AI assistance disclosed</p>'
 body+=f'<div class="links">{a(page,f"papers/{num}/manuscript/index.html","Full manuscript →")} {a(page,f"downloads/v0.16/papers/{num}/manuscript.pdf","PDF")} {a(page,"downloads/hackingmath-research-v0.16.zip","Code & data")}</div>'+md(overview)+f'<h2>Review and reproducibility</h2><p>{a(page,"review/index.html","Submit a mathematical review / review instructions")} · {a(page,"originality/index.html","Historical originality audit")} · {a(page,"reproduce/index.html","Reproduction instructions")}</p>'
 write(page,title,body,'Papers',True)
 page=f'papers/{num}/manuscript/index.html'
 body=f'<div class="links">{a(page,f"papers/{num}/index.html","← Paper overview")} {a(page,f"downloads/v0.16/papers/{num}/manuscript.pdf","PDF")} {a(page,"review/index.html","Review")}</div><br>'+md((p/'manuscript.md').read_text())
 write(page,title+' — manuscript',body,'Papers',True)
content_page('methodology/index.html','METHODOLOGY.md','Methodology','Methodology')
content_page('originality/index.html','ORIGINALITY.md','Historical originality')
content_page('references/index.html','REFERENCES.md','References')
content_page('licenses/index.html','LICENSES.md','Licensing')
content_page('audit/index.html','AUDIT.md','Mathematical audit')
content_page('reproduce/index.html','reproduce/README.md','Reproduce')
page='review/index.html'; body=md((src/'REVIEW_GUIDE.md').read_text())
if cfg['review_url']:
 # Keep the archived review guide intact while showing current submission instructions.
 body=body.replace('The planned channel is public GitHub Issues; an account is required to post.', 'Sign in to GitHub to submit a public review.')
 body=body.replace(' The link must be configured and tested before launch.', '')
 body+=f'<h2>Send a report</h2><p><a href="{escape(cfg["review_url"],quote=True)}/new?template=mathematical-review.md">Submit a mathematical review →</a> · <a href="{escape(cfg["review_url"],quote=True)}">View public reviews</a></p><p class="small">Anyone can read reports on GitHub. You can also download the template to draft your report offline.</p>'
else:
 body+='<h2>Send a report</h2><p class="notice">Preview only: the submission channel is not connected. Download the review template to prepare a report; no information is sent from this page.</p>'
body+=f'<p><a href="{rel("downloads/review-template.txt",page)}" download>Download review template</a></p>'
write(page,'Review',body,'Review',True)
(out/'downloads'/'review-template.txt').write_text('Paper number and version:\nTheorem/section/equation:\nCategory:\nPrecise claim:\nReasoning or reproducible example:\nSuggested correction:\nAttribution preference:\n')
page='about/index.html'; profile=('<p><a href="'+escape(cfg['linkedin_url'],quote=True)+'">LinkedIn profile</a></p>') if cfg['linkedin_url'] else '';profile+=('<p><a href="'+escape(cfg['github_url'],quote=True)+'">GitHub profile</a> · <a href="'+escape(cfg['github_url']+'/hackingmath.ai',quote=True)+'">Website repository</a></p>') if cfg.get('github_url') else '';write(page,'About','<h1>About hackingmath.ai</h1><p>Founded and edited by '+escape(cfg['byline'])+'.</p>'+profile+'<p>This site documents human-directed, AI-assisted mathematical research. The aim is to investigate specific questions, state precise claims, and make every argument open to examination.</p><p>We publish drafts with their limitations, code, references and corrections. The site is independent and is not a journal or a claim of expert endorsement.</p><p>'+a(page,'methodology/index.html','Read the research methodology')+' · '+a(page,'review/index.html','Help review the work')+'</p>','About',True)
page='versions/index.html';write(page,'Versions',md((src/'CHANGELOG.md').read_text())+f'<p>{a(page,"downloads/hackingmath-research-v0.16.zip","Download the research release")}</p><p>{a(page,"audit/index.html","Audit and dependencies")} · {a(page,"references/index.html","Reference record")} · {a(page,"originality/index.html","Follow-up originality audit")}</p>',reading=True)
(out/'robots.txt').write_text('User-agent: *\n'+('Allow: /\n' if cfg['public_release'] else 'Disallow: /\n'))
(out/'404.html').write_text('<!doctype html><html lang="en"><meta charset="utf-8"><title>Not found</title><h1>Page not found</h1><p><a href="/">Return to hackingmath.ai</a></p></html>')
(out/'.nojekyll').touch()
print('Built',sum(1 for p in out.rglob('*.html')),'HTML pages')
