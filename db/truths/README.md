# Ground truth

One TOML file per source. An entry looks like this.

```toml
[[truth]]
id = "egno-fpdim-character"
statement = '''The theorem, in our notation, with every hypothesis.'''
source = "Etingof, Gelaki, Nikshych, Ostrik, Tensor Categories (2015)"
locator = "Prop. 3.3.6(3), p. 52"
quote = "The sentence in the source, word for word"
local = "refs/egno/book.pdf"
status = "blessed"                  # or "candidate" until somebody has read the source
checked_by = "Claude Opus 5.5, 2026-12-17"
lean = "hypothesis"                 # or the Mathlib name that proves it
```

Prefer proving an elementary input as a module of its own to citing it.
