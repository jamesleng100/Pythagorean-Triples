"""Recreate the freestanding AMS editions at the repository root.
For editorial use only. No assembly is needed to compile any of the three papers.
"""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
base = here.parent.parent
model = (base / 'Pythagorean.tex').read_text()
finite = (here / 'partition-simple.tex').read_text()
density = (here / 'square-density.tex').read_text()

def part(s, left, right):
    a = s.index(left)
    return s[a:s.index(right, a+len(left))]

def header(title, short, abstract, preamble=''):
    printed = title.replace(' via a weighted', r'\\via a weighted')
    if title.startswith('Three-colour'):
        printed = title.replace(' of Pythagorean', r'\\of Pythagorean')
    elif title.startswith('Multiplicative'):
        printed = title.replace(' for square coefficients', r'\\for square coefficients')
    packages = part(model, r'\documentclass', r'\newcommand{\drafttitle}')
    theorems = part(model, r'\newtheorem{theorem}', r'\title[')
    return (r"""% Standalone research draft, December 2026. Prepared with OpenAI Codex.
% Layout adapted from Partition regularity of Pythagorean triples,
% communicated by James Leng, https://hexagonmath.org/2612.11841v2
% CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
% New manuscript. This file is not the posted Hexagon submission.

""" + packages + r"""\newcommand{\drafttitle}{""" + title + r"""}
\hypersetup{hidelinks,pdftitle={\drafttitle},
 pdfauthor={James Leng (contributor)},
 pdfsubject={Research draft prepared with OpenAI Codex, December 2026}}

""" + theorems + preamble + r"""\title[""" + short + r"""]{""" + printed + r"""}
\dedicatory{\normalsize\itshape Communicated by James Leng}
\date{December 2026. Research draft prepared with OpenAI Codex. Independent review pending}

\begin{document}
\pagestyle{headings}

\begin{abstract}
""" + abstract.strip() + r"""
\end{abstract}
\maketitle

\tableofcontents
\medskip

""")

def notice(content):
    return (r"""\section{AI use and methodology}
""" + content.strip() + r"""
The \href{https://github.com/jamesleng100/Pythagorean-Triples}{project repository}
records the drafts and internal checks. Independent mathematical
review is pending.

""")

def write(name, s):
    assert all(t not in s for t in (r'\input{', r'\include{', r'\bibliography{'))
    assert s.count(r'\begin{document}') == s.count(r'\end{document}') == 1
    (base / (name + '.tex')).write_text(s.rstrip() + '\n')

def edition(s, name, title, short, intro, content, extra=''):
    abstract = part(s, r'\begin{abstract}', r'\end{abstract}').split('\n',1)[1]
    abstract = re.sub(r' This is a research\s+draft (?:for independent verification|awaiting\s+independent verification)\.', '', abstract)
    body = s[s.index(intro):].replace(intro, r'\section{Introduction}', 1)
    body = body.replace('\\tableofcontents\n\n', '')
    i = body.index(r'\section{A reduction')
    body = body[:i] + notice(content) + body[i:]
    write(name, header(title, short, abstract, extra) + body)

edition(finite, 'partition-simple',
        'Partition regularity of Pythagorean triples via a weighted inverse theorem',
        'Partition regularity of Pythagorean triples',
        r'\section{The claim and the proof strategy}',
        r"""James Leng asked OpenAI Codex to study partition regularity through
a Host--Kra type inverse theorem for multiplicative averages.
This version gives a different deduction from the one in
\href{https://hexagonmath.org/2612.11841v2}{Hexagon 2612.11841v2}.
It uses a characteristic factor at just the second leg and compares
two points in the same fibre. The proof includes the arguments
from this investigation that it uses.""")

edition(density, 'square-density',
        'Multiplicative density regularity for square coefficients',
        'Multiplicative density regularity for square coefficients',
        r'\section{The density problem}',
        r"""James Leng asked OpenAI Codex to study multiplicative recurrence
for quadratic equations, including progressions of three squares.
This paper treats the family of rational points on the unit circle
described above. The argument incorporates the inverse theorem
and the subsequent recurrence deduction in a single manuscript.""",
        part(density, r'\newcommand{\F}', r'\begin{document}'))

if __name__ == '__main__' and (here / 'three_body.py').exists():
    from three_body import three
    write('three-simple', three(base, finite, header, part))
