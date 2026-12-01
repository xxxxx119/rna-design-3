#!/usr/bin/env python3
"""Generate self-contained LaTeX and reader-facing Markdown from paper-source.md.

Requires Pandoc with citeproc. Compiling paper.tex itself only needs a standard
LaTeX installation; BibTeX, Pandoc, and the Markdown source are not required then.
"""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
AUTHOR = 'xxxxx119'
REPOSITORY = 'https://github.com/xxxxx119/rna-design-3'
DOI = '10.5281/zenodo.24705571'


def pandoc(*args: str, input_text=None) -> str:
    return subprocess.run(
        ['pandoc', *args], cwd=HERE, input=input_text, text=True,
        capture_output=True, check=True,
    ).stdout


def main() -> None:
    source = (HERE / 'paper-source.md').read_text()
    tex = pandoc('paper-source.md', '--from=markdown+tex_math_single_backslash',
                 '--standalone', '--citeproc',
                 '--number-sections', '--to=latex', '--no-highlight',
                 '-V', 'papersize:a4', '-V', 'colorlinks=true',
                 '-V', 'linkcolor:blue', '-V', 'urlcolor:blue',
                 '-V', 'citecolor:blue')
    macros = (
        '% Release identifiers; changing these macros updates the displayed links.\n'
        r'\newcommand{\ReleaseAuthor}{' + AUTHOR + '}\n' +
        r'\newcommand{\RepositoryURL}{' + REPOSITORY + '}\n' +
        r'\newcommand{\ArtifactDOI}{' + DOI + '}\n'
    )
    tex = tex.replace(r'\usepackage{amsmath,amssymb}',
                      macros + '\n' + r'\usepackage{amsmath,amssymb}', 1)
    tex = tex.replace(r'\author{' + AUTHOR + '}', r'\author{\ReleaseAuthor}')
    tex = tex.replace('pdfauthor={' + AUTHOR + '}', r'pdfauthor={\ReleaseAuthor}')
    tex = tex.replace(
        'pdftitle={Designability of RNA Targets with Up to Three Length-2 Helices}',
        'pdftitle={Designability of RNA Targets with Up to Three Length-2 Helices: '
        'A Lean-Verified Modulo-8 Theorem and Optimal Universal Modulus}')
    tex = tex.replace(r'\url{' + REPOSITORY + '}',
                      r'\href{\RepositoryURL}{\texttt{\RepositoryURL}}')
    tex = tex.replace(r'\href{https://doi.org/' + DOI + '}{' + DOI + '}',
                      r'\href{https://doi.org/\ArtifactDOI}{\texttt{\ArtifactDOI}}')
    # A compact 10 pt bibliography prevents a DOI from becoming a lone final page.
    tex = tex.replace(r'\begin{CSLReferences}{1}{0}',
                      r'\begin{CSLReferences}{1}{0}' + '\n' + r'\small')
    (HERE / 'paper.tex').write_text(tex)

    # GFM has resolved author/date citations and the complete bibliography.
    body = pandoc('paper-source.md', '--from=markdown+tex_math_single_backslash',
                  '--citeproc', '--to=gfm', '--wrap=none')
    title = re.search(r'^title: "(.*)"$', source, re.M).group(1)
    subtitle = re.search(r'^subtitle: "(.*)"$', source, re.M).group(1)
    date = re.search(r'^date: "(.*)"$', source, re.M).group(1)
    abstract = re.search(r'^abstract: \|\n(.*?)\n---', source, re.M | re.S).group(1)
    abstract = '\n'.join(line[2:] if line.startswith('  ') else line
                         for line in abstract.splitlines())
    abstract = pandoc('--from=markdown', '--to=gfm', '--wrap=none',
                      input_text=abstract).strip()
    front = f'# {title}\n\n## {subtitle}\n\n**{AUTHOR}**  \n{date}\n\n## Abstract\n\n{abstract}\n\n'
    (HERE / 'paper.md').write_text(front + body)
    print('Generated paper.tex and paper.md; citations resolved in both.')


if __name__ == '__main__':
    main()
