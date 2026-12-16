# Build the Zhihu publishing kit

Edit the [EBO article](../pub/EBO/ebo-zhihu.md) and its [SVG figures](../pub/EBO/图源/). Run the commands below from the repository root, where `tools/` and `pub/` are located.

## Generate the complete kit

Install Python 3, Pandoc and PyMuPDF, then run

```sh
python3 tools/zhihuify.py pub/EBO/ebo-zhihu.md
```

The script converts the headings and math delimiters for Zhihu, renders SVG figures referenced as `图源/*.svg` to PNG at three times their original dimensions, and uses Pandoc to generate an offline MathML preview.

The script writes `知乎发布包/` and `知乎发布包.zip` next to the article in `pub/EBO/`. Git ignores both outputs. Each run overwrites generated files with the same names.

Open `图文预览.html` in a browser that supports MathML to check the layout. Follow `发布说明.txt` to import `导入知乎.md` into Zhihu.

## Convert Markdown only

Pass an output filename to convert headings and math delimiters while keeping the original image paths. This mode requires only the Python standard library.

```sh
python3 tools/zhihuify.py pub/EBO/ebo-zhihu.md pub/EBO/知乎发布包/仅文本.md
```
