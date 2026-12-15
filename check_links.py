from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit,unquote
root=Path(__file__).resolve().parent/'dist'
class Parser(HTMLParser):
 def __init__(self):super().__init__();self.links=[]
 def handle_starttag(self,tag,attrs):
  self.links.extend(v for k,v in attrs if k in ('href','src') and v)
count=0;missing=[]
for f in root.rglob('*.html'):
 p=Parser();p.feed(f.read_text())
 for href in p.links:
  u=urlsplit(href)
  if u.scheme or u.netloc or not u.path:continue
  name=unquote(u.path); t=root/name.lstrip('/') if name.startswith('/') else f.parent/name
  if t.is_dir():t=t/'index.html'
  if not t.exists():missing.append((str(f.relative_to(root)),href))
  count+=1
if missing:raise SystemExit(str(missing))
print(f'Checked {count} local link targets; none missing.')
