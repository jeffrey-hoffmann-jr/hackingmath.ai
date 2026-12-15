"""Generate GitHub Pages /docs files. Does not log in, push, or modify DNS."""
import argparse, json, re, shutil, subprocess, sys
from pathlib import Path
from urllib.parse import urlparse
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--github-user',required=True)
p.add_argument('--linkedin',required=True)
p.add_argument('--publish-ready',action='store_true',help='Generate indexable launch files for deployment after owner approval and review-channel setup.')
a=p.parse_args()
if not re.fullmatch(r'[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?',a.github_user):p.error('Invalid GitHub username')
u=urlparse(a.linkedin)
if u.scheme!='https' or u.hostname not in ('linkedin.com','www.linkedin.com') or not u.path.startswith('/in/') or len(u.path)<=4:p.error('Use the exact HTTPS LinkedIn personal profile URL')
cfg=json.loads((root/'site.json').read_text());cfg.update(linkedin_url=a.linkedin,github_url=f'https://github.com/{a.github_user}',review_url=f'https://github.com/{a.github_user}/hackingmath.ai/issues',public_release=a.publish_ready)
(root/'site.json').write_text(json.dumps(cfg,indent=2)+'\n')
subprocess.run([sys.executable,str(root/'build.py')],check=True)
subprocess.run([sys.executable,str(root/'check_links.py')],check=True)
docs=root/'docs'
if docs.exists():shutil.rmtree(docs)
shutil.copytree(root/'dist',docs)
(docs/'CNAME').write_text('hackingmath.ai\n')
print('Prepared docs/ for GitHub Pages. Nothing uploaded or published.')
