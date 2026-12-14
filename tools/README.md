# 生成知乎发布包

编辑 [EBO 原稿](../pub/EBO/ebo-zhihu.md) 和 [SVG 图源](../pub/EBO/图源/)。在仓库根目录运行

```sh
python3 tools/zhihuify.py pub/EBO/ebo-zhihu.md
```

完整打包需要 Python 3、Pandoc 和 PyMuPDF。脚本用 Pandoc 生成 MathML 离线预览，将原稿中相对路径为 `图源/*.svg` 的插图渲染为三倍分辨率的 PNG，并调整导入稿中的图片路径。

输出位于原稿旁的 `知乎发布包/` 和 `知乎发布包.zip`，均由 Git 忽略。每次运行会覆盖同名产物。打开 `图文预览.html` 检查排版，按 `发布说明.txt` 导入 `导入知乎.md`。

只需转换标题层级和公式格式时，指定输出文件即可。此模式仅依赖 Python 标准库，保留图片路径。

```sh
python3 tools/zhihuify.py pub/EBO/ebo-zhihu.md pub/EBO/知乎发布包/仅文本.md
```
