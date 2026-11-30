
from setuptools import Extension, setup
from Cython.Build import cythonize
from Cython.Compiler import Options

Options.docstrings = False
Options.embed_pos_in_docstring = False
Options.annotate = False

extensions = [
    Extension(
        name="main",
        sources=["main.pyx"],
        extra_compile_args=["-O3"],
    )
]

setup(
    name="donito-cython-build",
    ext_modules=cythonize(
        extensions,
        compiler_directives={
            "language_level": 3,
            "binding": True,
            "embedsignature": False,
            "emit_code_comments": False,
            "annotation_typing": True,
            "boundscheck": True,
            "wraparound": True,
        },
        annotate=False,
        build_dir="build/cython",
    ),
    zip_safe=False,
)
