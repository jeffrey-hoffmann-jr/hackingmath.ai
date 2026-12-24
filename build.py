from pathlib import Path
from html import escape
import json, subprocess, shutil, re, os, zipfile, hashlib
from xml.sax.saxutils import escape as xml_escape
root=Path(__file__).resolve().parent
out=root/'dist'; src=root/'content'; cfg=json.loads((root/'site.json').read_text())
if cfg['public_release'] and not all(cfg[x] for x in ['byline','review_url','license','linkedin_url']): raise SystemExit('Public release requires approved byline, review URL, license.')
if out.exists(): shutil.rmtree(out)
out.mkdir(); shutil.copytree(root/'assets',out/'assets')
release='v0.17'
def paper_release(num): return 'v0.19' if num=='001' else 'v0.20'
def paper_date(num): return '16 December 2026' if num=='001' else '24 December 2026'
titles={'001':'Scalar switching of the Gold cube','002':'Exact correlation fibers and optimal certificates for projected Gold lifts'}
summary={'001':'Which Boolean modifications of the Gold cube preserve its optimal differential property? The complete direct scalar-switch classification is machine-verified in Lean.','002':'How much can exact parallelogram correlations reveal about a hidden Boolean function? Lean verifies the full family of solutions and the exact minimum measurement count.'}
nav=[('Papers','index.html'),('Methodology','methodology/index.html'),('Review','review/index.html'),('About','about/index.html')]
def md(s):
 return subprocess.run(['pandoc','-f','markdown+tex_math_dollars','-t','html5','--mathml','--wrap=none'],input=s,text=True,capture_output=True,check=True).stdout
def rel(target, page): return os.path.relpath(target, str(Path(page).parent))
def write(page,title,body,active='',reading=False,paper=None):
 if (root/'formal'/'verification.html').exists() and page in ["papers/001/index.html","papers/001/manuscript/index.html","papers/001/learn/index.html","audit/index.html","review/index.html"]:
  body='<p class="notice"><strong>16 December 2026 — Paper 001:</strong> the unrestricted APN classification is machine-verified in Lean. The counting corollaries of Paper 001 are outside this proof. <a href="'+escape(rel('papers/001/verification/index.html',page),quote=True)+'">Verification evidence and scope →</a></p>'+body
 if page in ("papers/002/index.html","papers/002/learn/index.html","papers/002/manuscript/index.html","audit/index.html","review/index.html"):
  body='<p class="notice"><strong>Paper 002 · 24 December 2026</strong> · Lean verifies Theorems 1–3. <a href="'+escape(rel('papers/002/verification/index.html',page),quote=True)+'">See the proof and its limits →</a></p>'+body
 if page in ("papers/001/index.html","papers/001/manuscript/index.html"):
  body='<p class="notice"><strong>Attribution update, 16 December 2026:</strong> The full ITW 2009 paper by Budaghyan, Carlet and Leander has been examined. Its equation (6) and Corollary 4 establish the entire parameterized switched-cube family. Paper 001’s candidate contribution is the unrestricted completeness theorem. <a href="'+escape(rel('originality/index.html',page),quote=True)+'#paper001-attribution-update">Read the attribution and literature comparison</a>.</p>'+body
 canonical='https://hackingmath.ai/'+page.removesuffix('index.html')
 metadata=f'<link rel="canonical" href="{canonical}">'
 if paper:
  for name,value in {'citation_title':titles[paper],'citation_author':cfg['byline'],'citation_publication_date':('2026/12/16' if paper=='001' else '2026/12/24'),'citation_pdf_url':f'https://hackingmath.ai/papers/{paper}/manuscript.pdf','citation_abstract_html_url':f'https://hackingmath.ai/papers/{paper}/','citation_fulltext_html_url':f'https://hackingmath.ai/papers/{paper}/manuscript/','description':summary[paper]}.items():
   metadata+=f'<meta name="{name}" content="{escape(value,quote=True)}">'
 # Only manuscript pages get the versioned section and theorem anchors.
 if '/manuscript/' in page:
  body=re.sub(r'<h2 id="([^"]+)">(\d+)\. ',lambda m:f'<span id="{m[1]}"></span><h2 id="section-{m[2]}">{m[2]}. ',body)
  body=re.sub(r'<strong>Theorem (\d+)([^<]*)</strong>',lambda m:f'<strong id="theorem-{m[1]}">Theorem {m[1]}{m[2]}</strong>',body,count=3)
  links=[]
  for anchor,label in re.findall(r'<h2 id="([^"]+)">(.*?)</h2>',body):links.append(f'<li><a href="#{anchor}">{label}</a></li>')
  toc='<details class="toc" open><summary>Contents</summary><ol role="list">'+''.join(links)+'</ol></details>'
  # Put contents after the title, so the paper's identity comes first.
  body=re.sub(r'(</h1>)',lambda m:m[0]+toc,body,count=1)

 link=lambda target: escape(rel(target,page),quote=True)
 menu=''.join(f'<a href="{link(p)}"'+(' aria-current="page"' if n==active else '')+f'>{n}</a>' for n,p in nav)
 script=f'<script src="{link("assets/demo.js")}" defer></script>' if '/learn/' in page else ''
 if '<math ' in body:
  script+=f'<script src="{link("assets/math.js")}" defer></script>'
 html=f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><link rel="icon" href="{link('assets/favicon.svg')}">{metadata}<title>{escape(title)} | hackingmath.ai</title><link rel="stylesheet" href="{link('assets/site.css')}">'''+('' if cfg['public_release'] else '<meta name="robots" content="noindex,nofollow">')+f'''</head><body><a class="skip" href="#main">Skip to content</a><div class="shell"><header><a class="brand" href="{link('index.html')}">hackingmath.ai</a><nav aria-label="Main">{menu}</nav></header><main id="main" class="{'reading' if reading else ''}">{body}</main><footer><span>AI-assisted open research drafts · <a href="{link('review/index.html')}">Independent review welcome</a></span><span><a href="{link('originality/index.html')}">Prior art</a> · <a href="{link('licenses/index.html')}">Licensing</a> · <a href="{link('versions/index.html')}">Versions</a></span></footer></div>{script}</body></html>'''
 dest=out/page;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(html)
def a(page,target,label):
 download=' download' if target.endswith(('.bib','.tex','review-template.txt')) else ''
 return f'<a href="{escape(rel(target,page),quote=True)}"{download}>{escape(label)}</a>'
def content_page(page,filename,title,active=''):
 write(page,title,md((src/filename).read_text()),active,True)
# Preserve the published snapshots, not the current content tree.
for version in ('v0.16','v0.17'):
 archive=root/'archive'/version
 shutil.copytree(archive,out/'downloads'/version)
 shutil.copy2(root/'archive'/f'hackingmath-research-{version}.zip',out/'downloads'/f'hackingmath-research-{version}.zip')
# Paper-only editorial release: shared code/data remain the v0.17 release.
shutil.copytree(root/'archive'/'v0.18',out/'downloads'/'v0.18')
shutil.copy2(root/'archive'/'hackingmath-paper001-v0.18.zip',out/'downloads'/'hackingmath-paper001-v0.18.zip')
folder=out/'downloads'/'v0.19'
paper_dir=folder/'papers'/'001'
shutil.copytree(src/'papers'/'001',paper_dir)
(folder/'SHA256SUMS.txt').write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(folder)}\n' for p in sorted(folder.rglob('*')) if p.is_file() and p.name!='SHA256SUMS.txt'))
with zipfile.ZipFile(out/'downloads'/'hackingmath-paper001-v0.19.zip','w',zipfile.ZIP_DEFLATED) as z:
 for p in sorted(folder.rglob('*')):
  if p.is_file(): z.write(p,p.relative_to(folder))
folder=out/'downloads'/'v0.20'
paper_dir=folder/'papers'/'002'
shutil.copytree(src/'papers'/'002',paper_dir)
(folder/'SHA256SUMS.txt').write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(folder)}\n' for p in sorted(folder.rglob('*')) if p.is_file() and p.name!='SHA256SUMS.txt'))
with zipfile.ZipFile(out/'downloads'/'hackingmath-paper002-v0.20.zip','w',zipfile.ZIP_DEFLATED) as z:
 for p in sorted(folder.rglob('*')):
  if p.is_file():
   info=zipfile.ZipInfo(p.relative_to(folder).as_posix(),(2026,12,24,0,0,0))
   z.writestr(info,p.read_bytes(),compress_type=zipfile.ZIP_DEFLATED)
page='index.html'
body='<p class="eyebrow">Independent research · Open to criticism</p><h1>Exploring mathematics<br>through artificial intelligence.</h1><p class="lede">An open collection of mathematical investigations, proposed proofs, and reproducible experiments. Read the work, test the arguments, and help correct what we get wrong.</p><p class="notice">These AI-assisted research drafts seek independent review. They have not been peer reviewed. Historical originality and independent mathematical validation remain unresolved.</p><p>Start with the plain-language overview of either paper, work through the definitions and exact finite examples, or inspect the formal proof. Each result states what has been checked and what remains open.</p><h2 class="section-label">Research papers</h2>'
for num,title in titles.items():
 body+=f'<article class="paper-row"><div class="number">{num}</div><div><p class="meta">Open manuscript · {paper_release(num)} · {paper_date(num)}</p><h3>{a(page,f"papers/{num}/index.html",title)}</h3><p>{escape(summary[num])}</p><div class="links">{a(page,f"papers/{num}/index.html","Overview →")} {a(page,f"downloads/{paper_release(num)}/papers/{num}/manuscript.pdf","PDF")} {a(page,f"papers/{num}/verification/index.html","Verification")} {a(page,"review/index.html","Review")}</div></div></article>'
body+='<p class="small">Both papers include exact finite checks in dimensions 7–12. The verification pages distinguish the general results from the finite proofs.</p>'
write(page,'Papers',body,'Papers')
for num,title in titles.items():
 page=f'papers/{num}/index.html'; p=src/'papers'/num
 overview=(p/'overview.md').read_text().split('\n',1)[1]
 # Extract the complete first abstract paragraph regardless of blank-line convention.
 abstract=(p/'manuscript.md').read_text().split('## Abstract',1)[1].strip().split('\n\n',1)[0]
 bib=f'@misc{{hoffmann2026hm{num},\n  author = {{Hoffmann, Jeffrey}},\n  title = {{{title}}},\n  year = {{2026}},\n  howpublished = {{hackingmath.ai, Paper {num}, open research manuscript {paper_release(num)}}},\n  url = {{https://hackingmath.ai/downloads/{paper_release(num)}/papers/{num}/manuscript.pdf}},\n  note = {{Human initiator and editor; extensive ChatGPT assistance disclosed}}\n}}\n'
 (out/f'papers/{num}').mkdir(parents=True,exist_ok=True)
 (out/f'papers/{num}/citation.bib').write_text(bib)
 shutil.copy2(p/'manuscript.pdf',out/f'papers/{num}/manuscript.pdf')
 body=f'<p class="eyebrow">Paper {num} / {paper_release(num)}</p><h1>{escape(title)}</h1><p class="status">Open research manuscript</p>'
 if cfg['byline']:body+=f'<p class="meta">{escape(cfg["byline"])} · AI assistance disclosed</p>'
 body+=f'<div class="links">{a(page,f"papers/{num}/learn/index.html","Learn the mathematics →")} {a(page,f"papers/{num}/manuscript/index.html","Full manuscript →")} {a(page,f"downloads/{paper_release(num)}/papers/{num}/manuscript.pdf","PDF")} {a(page,"downloads/hackingmath-research-v0.17.zip","v0.17 code & data")} {a(page,f"papers/{num}/citation.bib","BibTeX")} {a(page,f"downloads/{paper_release(num)}/papers/{num}/manuscript.tex","LaTeX")}</div>'+md(overview)+ '<h2>Abstract</h2>'+md(abstract)+f'<h2>Review and reproducibility</h2><p>{a(page,"review/index.html","Submit a mathematical review / review instructions")} · {a(page,"originality/index.html","Historical originality audit")} · {a(page,"reproduce/index.html","Reproduction instructions")}</p>'
 write(page,title,body,'Papers',True,paper=num)
 page=f'papers/{num}/learn/index.html'
 if num=='001':
  demo='<section class="experiment" id="switch-demo"><h2>Finite-field switch experiment</h2><label for="switch-select">Choose a function</label><select id="switch-select"><option value="cube">Original cube</option><option value="switch">Cube + trace of x⁹</option><option value="bad">Cube + indicator of x=0</option></select><output aria-live="polite">Enable JavaScript to run this finite calculation.</output></section>'
 else:
  demo='<section class="experiment" id="correlation-demo"><h2>Compare exact observations</h2><p>The signed sum counts all 8,192 terms. Divide by 8,192 to obtain the average sign.</p><label for="corr-select">Choose a measurement</label><select id="corr-select"><option value="singular">Singular direction pair</option><option value="balanced">Nonsingular direction pair</option><option value="witness">Nonsingular pair with hidden parity difference</option><option value="six">Six-point distinguishing parity</option></select><output aria-live="polite">Enable JavaScript to run this finite calculation.</output></section>'
 write(page,'Learn — '+title,'<div class="links">'+a(page,f'papers/{num}/index.html','← Paper overview')+' '+a(page,f'papers/{num}/manuscript/index.html','Formal manuscript')+'</div>'+md((p/'learn.md').read_text())+demo,'Papers',True)
 page=f'papers/{num}/manuscript/index.html'
 body=f'<div class="links">{a(page,f"papers/{num}/index.html","← Paper overview")} {a(page,f"downloads/{paper_release(num)}/papers/{num}/manuscript.pdf","PDF")} {a(page,"review/index.html","Review")}</div><br>'+md((p/'manuscript.md').read_text())
 write(page,title+' — manuscript',body,'Papers',True,paper=num)
if (root/'formal'/'verification.html').exists():
 write('papers/001/verification/index.html','Paper 001 — Formal verification',(root/'formal'/'verification.html').read_text(),reading=True)
write('papers/002/verification/index.html','Paper 002 — Formal verification',md((root/'formal'/'paper002-verification.md').read_text()),reading=True)
content_page('methodology/index.html','METHODOLOGY.md','Methodology','Methodology')
content_page('originality/index.html','ORIGINALITY.md','Historical originality')
content_page('references/index.html','REFERENCES.md','References')
content_page('licenses/index.html','LICENSES.md','Licensing')
content_page('audit/index.html','AUDIT.md','Mathematical audit')
page='reproduce/index.html'
write(page,'Reproduce','<h1>Research downloads</h1><div class="links">'+a(page,'downloads/hackingmath-paper002-v0.20.zip','Paper 002 v0.20')+' '+a(page,'downloads/hackingmath-paper001-v0.19.zip','Paper 001 v0.19')+' '+a(page,'downloads/hackingmath-research-v0.17.zip','v0.17 code and data ZIP')+' '+a(page,'downloads/v0.17/SHA256SUMS.txt','SHA-256 manifest')+' '+a(page,'downloads/v0.17/reproduce/projected_certificates.json','Exact certificates')+' '+a(page,'downloads/v0.17/reproduce/verify_release.py','Verifier')+'</div>'+md((src/'reproduce/README.md').read_text().replace('# Reproducing papers 001 and 002','## Reproducing papers 001 and 002',1)),reading=True)
page='review/index.html'; body=md((src/'REVIEW_GUIDE.md').read_text())
if cfg['review_url']:
 body+=f'<h2>Send a report</h2><p><a href="{escape(cfg["review_url"],quote=True)}/new?template=mathematical-review.md">Submit a mathematical review →</a> · <a href="{escape(cfg["review_url"],quote=True)}">View public reviews</a></p><p class="small">Anyone can read reports on GitHub. You can also download the template to draft your report offline.</p>'
else:
 body+='<h2>Send a report</h2><p class="notice">Preview only: the submission channel is not connected. Download the review template to prepare a report; no information is sent from this page.</p>'
body+=f'<p>{a(page,"downloads/review-template.txt","Download review template")}</p>'
write(page,'Review',body,'Review',True)
(out/'downloads'/'review-template.txt').write_text('Paper number and version:\nTheorem/section/equation:\nCategory:\nPrecise claim:\nReasoning or reproducible example:\nSuggested correction:\nAttribution preference:\n')
page='about/index.html'; profile=('<p><a href="'+escape(cfg['linkedin_url'],quote=True)+'">LinkedIn profile</a></p>') if cfg['linkedin_url'] else '';profile+=('<p><a href="'+escape(cfg['github_url'],quote=True)+'">GitHub profile</a> · <a href="'+escape(cfg['github_url']+'/hackingmath.ai',quote=True)+'">Website repository</a></p>') if cfg.get('github_url') else '';write(page,'About','<h1>About hackingmath.ai</h1><p>Founded and edited by '+escape(cfg['byline'])+'.</p>'+profile+'<p>This site documents human-directed, AI-assisted mathematical research. The aim is to investigate specific questions, state precise claims, and make every argument open to examination.</p><p>We publish drafts with their limitations, code, references and corrections. The site is independent and is not a journal or a claim of expert endorsement.</p><p>'+a(page,'methodology/index.html','Read the research methodology')+' · '+a(page,'review/index.html','Help review the work')+'</p>','About',True)
page='versions/index.html';write(page,'Versions',md((src/'CHANGELOG.md').read_text())+f'<p>{a(page,"downloads/hackingmath-paper002-v0.20.zip","Download Paper 002 v0.20 (PDF, Markdown, LaTeX and checksums)")}</p><p>{a(page,"downloads/hackingmath-paper001-v0.19.zip","Download Paper 001 v0.19 (PDF, Markdown, LaTeX and checksums)")}</p><p>{a(page,"downloads/hackingmath-paper001-v0.18.zip","Archive: Paper 001 v0.18")}</p><p>{a(page,"downloads/hackingmath-research-v0.17.zip","Archive: v0.17 research release and Paper 002")}</p><p>{a(page,"downloads/hackingmath-research-v0.16.zip","Archive: v0.16 research release")}</p><p>{a(page,"audit/index.html","Audit and dependencies")} · {a(page,"references/index.html","Reference record")} · {a(page,"originality/index.html","Follow-up originality audit")}</p>',reading=True)
(out/'robots.txt').write_text('User-agent: *\n'+('Allow: /\nSitemap: https://hackingmath.ai/sitemap.xml\n' if cfg['public_release'] else 'Disallow: /\n'))
(out/'404.html').write_text('<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><link rel="icon" href="/assets/favicon.svg"><title>Not found</title><main><h1>Page not found</h1><p><a href="/">Return to hackingmath.ai</a></p></main></html>')
(out/'.nojekyll').touch()
urls=['https://hackingmath.ai/'+str(p.relative_to(out)).removesuffix('index.html') for p in sorted(out.rglob('index.html'))]
(out/'sitemap.xml').write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'+''.join('<url><loc>'+xml_escape(u)+'</loc></url>\n' for u in urls)+'</urlset>\n')
print('Built',sum(1 for p in out.rglob('*.html')),'HTML pages')
