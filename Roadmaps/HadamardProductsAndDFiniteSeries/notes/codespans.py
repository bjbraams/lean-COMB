"""List README code spans that look like Lean identifiers and are absent from Suggested.lean."""
import re, sys
readme = open('README.md').read()
lean = open('Suggested.lean').read()
spans = set(re.findall(r'`([^`\n]+)`', readme))
ident = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.₀-₉]*$")
missing = []
for s in sorted(spans):
    if not ident.match(s) or s.endswith('.lean') or s.endswith('.md'):
        continue
    names = [s] + ([s.split('.', 1)[1]] if '.' in s else [])
    if not any(re.search(r'(?<![A-Za-z0-9_.])' + re.escape(n) + r'(?![A-Za-z0-9_\'])', lean)
               for n in names):
        missing.append(s)
print('\n'.join(missing))
long = [i + 1 for i, l in enumerate(readme.splitlines()) if len(l) > 100]
print('long README lines:', long)
long = [i + 1 for i, l in enumerate(lean.splitlines()) if len(l) > 100]
print('long Lean lines:', long)
