"""Generate PDF and standalone TeX from the canonical Markdown+LaTeX math source."""
from pathlib import Path
import subprocess, argparse
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--paper',choices=['001','002'],action='append')
for num in (parser.parse_args().paper or ('001','002')):
 p=root/'content'/'papers'/num
 title,body=(p/'manuscript.md').read_text().split('\n',1)
 if num=='002':
  # Pandoc prints the dated release line in its title block.
  body=body.lstrip().split('\n',1)[1]
 args=['pandoc','-f','markdown+tex_math_dollars','-s','-V','documentclass=article','-V','fontsize=11pt','-V','geometry=margin=0.85in','-V','colorlinks=true','-V','linkcolor=black','-V','urlcolor=blue','-V','mainfont=DejaVu Serif','-V','mathfont=DejaVu Math TeX Gyre','--pdf-engine=xelatex','--toc','--toc-depth=2','-M','title='+title.removeprefix('# '),'-M','author=Jeffrey Hoffmann (human initiator and editor)','-M',('date=Open research manuscript · v0.19 · 16 December 2026' if num=='001' else 'date=Open research manuscript · v0.20 · 24 December 2026')]
 subprocess.run(args+['-t','latex','-o',str(p/'manuscript.tex')],input=body,text=True,check=True)
 subprocess.run(args+['-o',str(p/'manuscript.pdf')],input=body,text=True,check=True)
 print('Typeset',num)
