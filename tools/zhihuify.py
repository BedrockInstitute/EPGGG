#!/usr/bin/env python3
"""Convert a Markdown article for Zhihu or build its offline publishing kit.

    python3 tools/zhihuify.py pub/EBO/ebo-zhihu.md
    python3 tools/zhihuify.py input.md output.md

The first form needs Pandoc and PyMuPDF. The second only converts text.
"""
import argparse
import re
import subprocess
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

DISPLAY = re.compile(r'^\$\$\n(.*?)\n\$\$$', re.S | re.M)
FIGURE = re.compile(r'(!\[([^\]]*)\]\()图源/([^/()]+)\.svg\)')


def transform_text(text):
    # Keep each display on one line so the editor cannot inject <br> tags.
    def join(match):
        body = ' '.join(line.strip() for line in match[1].splitlines() if line.strip())
        return '$$' + body + '$$'

    text = DISPLAY.sub(join, text)
    text = re.sub(r'^#(?=#+ )', '', text, flags=re.M)
    return re.sub(r'(?<!\$)\$(?!\$)', '$$', text)


def restore_array_grid(match):
    # Pandoc keeps the rules in the TeX annotation but drops them from MathML.
    math = match[0]
    if not re.search(r'\\begin\{array\}\{\|(?:[lcr]\|)+\}\s*\\hline\b', math):
        return math
    # A final row break before the bottom rule can create an empty MathML row.
    grid = re.sub(r'<mtr><mtd\b[^>]*></mtd></mtr>(?=</mtable>)', '', math)
    if grid.count(r'\hline') != grid.count('<mtr>') + 1:
        return math
    return grid.replace('<mtable>', '<mtable class="ruled">', 1)


def preview(markdown):
    result = subprocess.run(
        ['pandoc', '-f', 'markdown-implicit_figures', '-t', 'html',
         '--math-method=mathml', '--wrap=none', '--fail-if-warnings'],
        input=markdown, encoding='utf-8', stdout=subprocess.PIPE, check=True)
    body = re.sub(r'<math\b.*?</math>', restore_array_grid, result.stdout, flags=re.S)
    return """<!doctype html>
<html lang="zh-CN"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>知乎图文预览</title>
<style>
body{max-width:43rem;margin:3rem auto;padding:0 5%;font:18px/1.85 system-ui;color:#142237}
h1,h2,h3{line-height:1.4} h1{font-size:1.7em} h2{margin-top:2em;font-size:1.45em}
a{color:#165796} blockquote{margin:0;border-left:3px solid #165796;padding-left:1em}
img{display:block;width:100%;max-width:620px;margin:auto}
table{width:100%;border-collapse:collapse} th{background:#edf3fa}
td,th{padding:.45em;border-bottom:1px solid #dae0e6}
mtable.ruled{border-collapse:collapse;border-spacing:0}
mtable.ruled>mtr>mtd{border:1px solid currentColor;padding:.3em .55em}
p:has(math[display=block]){overflow-x:auto}
@media(max-width:600px){body{font-size:16px}table{font-size:.84em}}
</style><body>""" + body + '</body></html>'


def build(source, text):
    name = '知乎发布包'
    folder = source.parent / name
    assets = {}
    images = {}

    def render(match):
        import pymupdf
        svg = source.parent / '图源' / (match[3] + '.svg')
        png = Path('figures') / (svg.stem + '.png')
        with pymupdf.open(svg) as doc:
            assets[png] = doc[0].get_pixmap(matrix=pymupdf.Matrix(3, 3)).tobytes('png')
        images[png] = match[2]
        return match[1] + png.as_posix() + ')'

    article = FIGURE.sub(render, text)
    files = {
        '导入知乎.md': transform_text(article),
        '图文预览.html': preview(article),
        '发布说明.txt': (
            text.splitlines()[0].lstrip('# ') + '\n\n'
            '保持目录结构，用支持 MathML 的浏览器打开「图文预览.html」核对排版。\n'
            '在知乎导入「导入知乎.md」，无需再次转换。若标题重复，只保留标题栏中的一份。\n'
            '若图片未显示，按下列顺序用 figures 中的 PNG 替换图片占位，保留正文图注。\n\n'
            + '\n'.join(f'{p.name}  {alt}' for p, alt in images.items())
            + '\n\n发布前对照预览检查公式、图式箭头、表格和开头引用。\n')
    }
    assets.update({Path(file): text.encode('utf-8') for file, text in files.items()})
    archive = folder.with_suffix('.zip')
    # Only include the files generated from this article.
    with ZipFile(archive, 'w', ZIP_DEFLATED) as z:
        for path, data in assets.items():
            (folder / path).parent.mkdir(parents=True, exist_ok=True)
            (folder / path).write_bytes(data)
            z.writestr((Path(name) / path).as_posix(), data)
    print(folder, archive, sep='\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', nargs='?', type=Path, help='Convert text only')
    args = parser.parse_args()
    try:
        text = args.source.read_text(encoding='utf-8')
        if args.output:
            if args.source.resolve() == args.output.resolve():
                parser.error('Use a separate output file to preserve the source.')
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(transform_text(text), encoding='utf-8')
        else:
            build(args.source, text)
    except (OSError, ImportError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
