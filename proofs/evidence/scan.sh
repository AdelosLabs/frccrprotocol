#!/usr/bin/env bash
# Scan the Isabelle proofs for admitted steps and count what they prove. Run from proofs/isabelle.
echo "files checked:"; ls *.thy next/*.thy | wc -l; echo
echo "shortcut keywords (sorry, oops, axiomatization, quick_and_dirty) per file:"
grep -cE "\bsorry\b|\boops\b|axiomatization|quick_and_dirty" *.thy next/*.thy; echo
echo "theorems and lemmas proved:"; cat *.thy next/*.thy | grep -cE "^\s*(lemma|theorem|corollary)\b"; echo
echo "lines of proof:"; cat *.thy next/*.thy | wc -l
