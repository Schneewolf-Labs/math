#!/usr/bin/env bash
# Self-test for wowii_check.c. Run from the repo root.
set -u
D=problems/wowii-graffiti/scripts
GENG=${GENG:-/home/nbeerbower/opt/nauty2_9_3/geng}
# Do not rebuild wowii_check if it exists (it may be in use by long runs);
# the stream build has its own name and is always (re)made.
if [ ! -x "$D/wowii_check" ]; then make -s -C "$D" wowii_check || { echo "build failed"; exit 1; }; fi
make -s -C "$D" wowii_check_stream || { echo "stream build failed"; exit 1; }
P="$D/wowii_check"
PS="$D/wowii_check_stream"
fail=0

# check <graph6> "field=value ..."  (only hand-derived values are asserted)
check() {
  local g=$1; shift
  local line; line=$(echo "$g" | "$P" --dump 2>/dev/null)
  for kv in $*; do
    case " $line " in *" $kv "*) ;; *) echo "FAIL $g: expected $kv"; echo "  got: $line"; fail=1;; esac
  done
}

# K3
check 'Bw' n=3 m=3 dmin=2 dmax=2 alpha=1 rad=1 Ls=2 b=2 tree=2 kappa=2 hp=1 d2nd=2 annih=1 gt=2 g2=2 idom=1 mu=1 pc=1 swc=0 mde=1 \
  c84=1:1:2 c389a=0:-:- c389af=1:2:14 c418b=0:-:- c434d=0:-:-
# C4
check 'Cr' n=4 m=4 alpha=2 rad=2 Ls=2 b=4 tree=3 kappa=2 hp=1 annih=2 gt=2 g2=2 idom=2 mu=2 pc=1 swc=1 mde=2 \
  c298=1:2:2 c418b=1:2:4 c434d=1:2:2 c434e=1:2:3
# K4
check 'C~' n=4 m=6 alpha=1 rad=1 Ls=3 b=2 tree=2 kappa=3 hp=1 gt=2 g2=2 idom=1 mu=2 pc=1 swc=0 mde=1 c84=1:2/3:2
# star K_{1,3}
check 'Cs' n=4 m=3 dmin=1 dmax=3 alpha=3 rad=1 Ls=3 b=4 tree=4 kappa=1 hp=0 d2nd=1 annih=3 gt=2 g2=3 idom=1 mu=1 pc=2 swc=2 mde=3 \
  c190=0:-:- c199=0:-:-
# P4
check 'CU' n=4 m=3 alpha=2 rad=2 Ls=2 b=4 tree=4 kappa=1 hp=1 annih=2 gt=2 g2=3 idom=2 mu=2 pc=1 swc=1 mde=2
# C5
check 'Dhc' n=5 m=5 alpha=2 rad=2 Ls=2 b=4 tree=4 kappa=2 hp=1 gt=3 g2=3 idom=2 mu=2 pc=1 swc=2 mde=3
# P5
check 'DQo' n=5 m=4 alpha=3 rad=2 Ls=2 b=5 tree=5 kappa=1 hp=1 mu=2 pc=1 mde=3
# K5
check 'D~{' n=5 m=10 alpha=1 Ls=4 b=2 kappa=4 hp=1 gt=2 g2=2 idom=1 mu=2 swc=0 mde=1
# K_{3,3}
check 'Es\o' n=6 m=9 alpha=3 rad=2 Ls=4 b=6 tree=4 kappa=3 hp=1 gt=2 g2=3 idom=3 mu=3 swc=2 mde=3
# Petersen
check 'IheA@GUAo' n=10 m=15 alpha=4 rad=2 Ls=6 b=7 kappa=3 hp=1 gt=4 g2=4 idom=3 mu=5 swc=6 mde=7 c190=0:-:-

# Consistency identities (theorems) on all connected graphs n<=7.
for k in 2 3 4 5 6 7; do
  "$GENG" -cq $k | "$P" --dump 2>/dev/null | awk '
  { for (i=2;i<=NF;i++){ split($i,a,"="); v[a[1]]=a[2] }
    bad=""
    if (v["alpha"]>v["b"]) bad=bad" alpha<=b"
    if (v["tree"]>v["b"]) bad=bad" tree<=b"
    if ((v["hp"]==1)!=(v["pc"]==1)) bad=bad" hp<=>pc=1"
    if (v["kappa"]>v["dmin"]) bad=bad" kappa<=dmin"
    if (2*v["mu"]>v["n"]) bad=bad" 2mu<=n"
    if (v["alpha"]+v["mu"]>v["n"]) bad=bad" alpha+mu<=n"
    if (v["idom"]>v["alpha"]) bad=bad" idom<=alpha"
    if (v["gt"]<2 || v["gt"]>v["n"]) bad=bad" 2<=gt<=n"
    if (v["g2"]>v["n"] || v["g2"]<v["idom"]*0) bad=bad" g2<=n"
    if (v["n"]>=3 && v["Ls"]<v["dmax"]) bad=bad" Ls>=dmax"
    if (v["swc"]>v["n"]-1-v["dmin"]) bad=bad" swc<=n-1-dmin"
    if (v["tree"]<v["rad"]+1) bad=bad" tree>=rad+1"
    if (v["annih"]<int(v["n"]/2)) bad=bad" annih>=n/2"
    if (v["mde"]<1 || v["mde"]>v["n"]) bad=bad" 1<=mde<=n"
    if (v["d2nd"]<v["dmin"] || v["d2nd"]>v["dmax"]) bad=bad" dmin<=d2nd<=dmax"
    if (v["kappa"]==v["n"]-1 && v["m"]!=v["n"]*(v["n"]-1)/2) bad=bad" kappa=n-1=>complete"
    if (v["m"]==v["n"]-1 && (v["tree"]!=v["n"] || v["b"]!=v["n"])) bad=bad" tree:tree=b=n"
    if (bad!="") { print "FAIL identity" bad ": " $0; nb++ }
    cnt++
  }
  END { if (nb>0) exit 1; if (cnt==0) { print "FAIL no graphs"; exit 1 } }' || fail=1
done

# (a) streaming build must give byte-identical --dump output, n<=7 connected.
for k in 1 2 3 4 5 6 7; do
  if ! cmp -s <("$GENG" -cq $k | "$P" --dump 2>/dev/null) <("$GENG" -cq $k | "$PS" --dump --stream 2>/dev/null); then
    echo "FAIL stream dump differs at n=$k"; fail=1
  fi
done

# (b) positive control: local search must find a violation of the false
# pseudo-conjecture "tree <= n-2" from dense random starts (n=12, fixed seed).
OUT="$D/../results/search/selftest"
mkdir -p "$OUT"; rm -f "$OUT"/viol_test_tree_n12.txt
if ! python3 "$D/wowii_local_search.py" --conj test_tree --n 12 --seed 1 --steps 600 \
     --min-density 0.5 --stop-on-viol --checker "$PS" --out "$OUT" 2>/dev/null | grep -q '^VIOL test_tree '; then
  echo "FAIL positive control: local search found no test_tree violation"; fail=1
fi

if [ $fail -eq 0 ]; then echo "selftest_c: PASS"; else echo "selftest_c: FAIL"; fi
exit $fail
