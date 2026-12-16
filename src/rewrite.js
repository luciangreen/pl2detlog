/* pl2detlog source rewrites (MNN): Prolog to Prolog, before conversion, each derived from first principles.
   rewrite(src) -> { text, steps: [{ pred, rule, proof }] }; text is src itself when nothing applies.

   1. Solve for the last generator.  In a body  ..., between(Lo, Hi, X), E1 =:= E2, ...  (or a one-clause
      predicate that is such a between/3, unfolded) where X is a variable that appears once in E1 =:= E2, as
      +X or -X in a sum, and every other variable of the test is an integer bound by an earlier goal:
        E1 =:= E2  <=>  X = S  for the one integer S that isolates X (E1 - E2 is linear in X with
        coefficient +1 or -1), and between/3 enumerates each integer of [Lo, Hi] once, in order.
      So  between(Lo, Hi, X), E1 =:= E2  has the same answers, in the same order, as
          X is S, Lo =< X, X =< Hi
      (at most one answer instead of a search over Hi - Lo + 1 values).

   2. Accumulate an appended result.  A predicate
        p([], []).
        p([H|T], R) :- p(T, RT), append(RT, E, R).     (append/3, or a predicate that is append: see below)
      with E a closed list whose variables are H's, computes p(L) = p(T) ++ E.  Let acc(L, A) = p(L) ++ A.
      Then  acc([], A) = A  and  acc([H|T], A) = (p(T) ++ E) ++ A = p(T) ++ (E ++ A) = acc(T, E ++ A),
      by the associativity of ++ on proper lists, and p(L) = acc(L, []).  For a proper list L that is
        p__acc([], A, A).
        p__acc([H|T], A, R) :- p__acc(T, [e1, ..., ek|A], R).
      which is linear where p is quadratic.  Both are deterministic on a proper list, and the result is
      unified with R once it is complete in both, so a bound R gives the same answer.  For any other L
      (a partial list, a variable) p keeps its own clauses:  p(L, R) :- ( is_list(L) -> p__acc(L, [], R)
      ; p__orig(L, R) ).
      A predicate is append when its clauses are, up to renaming,
        a([], L, L).   a([H|T], L, [H|R]) :- a(T, L, R).

   3. Fuse a map into the fold that reads it.  In a body  ..., maplist(F, L, D), foldl(G, D, A0, S), ...
      (either goal may be a one-clause predicate that is just that call, unfolded) where
        F(X, Y) :- Y is E1.     (E1's only variable is X)
        G(Y, B0, B) :- B is E2.  (E2's variables are among Y, B0)   and A0 is a number,
      both goals walk the same list D element by element, so by induction on the length of L
        maplist(F, L, D), foldl(G, D, A0, S)  <=>  mf(L, D, A0, S)  where
        mf([], [], A, A).
        mf([X|Xs], [Y|Ys], B0, B) :- Y is E1, B1 is E2, mf(Xs, Ys, B1, B).
      Same answers in the same order (for an unbound L both enumerate lists by length), and the same
      errors: an error can only come from Y is E1 (X not a number), since Y and B0 are then numbers and
      B is E2 cannot fail or raise; that error is met on the same element in both. D is still built.

   4. SUPEROPT: a counting-down recurrence with an added polynomial step, and a polynomial sum over
      between/3, get the cheapest proved closed form (see the derivation at superoptRec below). */
(function (P) {
  'use strict';
  const D = P.deref;
  const { Cmp, Int, Atom, Var, show } = P;
  const isV = t => D(t).t === 'v';
  const keyOf = g => { g = D(g); return g.t === 'c' ? g.f + '/' + g.a.length : g.t === 'a' ? g.n + '/0' : null; };
  const conj = gs => gs.reduce((a, g) => (a ? Cmp(',', [a, g]) : g), null) || Atom('true');
  const flat = b => { b = D(b); return b.t === 'c' && b.f === ',' && b.a.length === 2 ? flat(b.a[0]).concat(flat(b.a[1])) : [b]; };
  const isNil = t => { t = D(t); return t.t === 'a' && t.n === '[]'; };
  const consOf = t => { t = D(t); return t.t === 'c' && t.f === '.' && t.a.length === 2 ? [D(t.a[0]), D(t.a[1])] : null; };
  const isTrue = b => { b = D(b); return b.t === 'a' && b.n === 'true'; };
  const intC = t => { t = D(t); return t.t === 'n' && !t.f && Number.isSafeInteger(t.v); };
  const occurs = (v, t) => { t = D(t); return t === v || (t.t === 'c' && t.a.some(a => occurs(v, a))); };
  const vars = t => P.termVars(t).map(D);

  // ---- 1. solve for the last generator ----
  // between(Lo, Hi, X) itself, or a call of a one-clause predicate g(V) :- between(Lo, Hi, V)
  function generator(prog, g) {
    g = D(g);
    if (keyOf(g) === 'between/3' && intC(g.a[0]) && intC(g.a[1]) && isV(g.a[2])) return { lo: D(g.a[0]).v, hi: D(g.a[1]).v, x: D(g.a[2]) };
    const k = keyOf(g); const cls = k && prog.preds.get(k);
    if (!cls || cls.length !== 1 || g.a.length !== 1 || !isV(g.a[0])) return null;
    const h = D(cls[0].head), b = D(cls[0].body);
    if (!isV(h.a[0]) || keyOf(b) !== 'between/3' || !intC(b.a[0]) || !intC(b.a[1]) || D(b.a[2]) !== D(h.a[0])) return null;
    return { lo: D(b.a[0]).v, hi: D(b.a[1]).v, x: D(g.a[0]), unfolded: k };
  }
  // the coefficient (+1 or -1) of X in an additive expression where X appears once, or 0 if not of that form
  function coef(t, x) {
    t = D(t);
    if (t === x) return 1;
    if (!occurs(x, t)) return 0;
    if (t.t === 'c' && t.a.length === 2 && t.f === '+') return coef(t.a[0], x) || coef(t.a[1], x);
    if (t.t === 'c' && t.a.length === 2 && t.f === '-') return coef(t.a[0], x) || -coef(t.a[1], x);
    if (t.t === 'c' && t.a.length === 1 && t.f === '-') return -coef(t.a[0], x);
    return NaN; // X under * or a function: not linear with a unit coefficient
  }
  const arith = t => { t = D(t); return t.t === 'v' || intC(t) || (t.t === 'c' && ((t.a.length === 2 && ['+', '-', '*'].includes(t.f)) || (t.a.length === 1 && t.f === '-')) && t.a.every(arith)); };
  // t with X replaced by 0, simplified where 0 was added or subtracted
  function zero(t, x) {
    t = D(t);
    if (t === x) return Int(0);
    if (t.t !== 'c') return t;
    const a = t.a.map(u => zero(u, x));
    const z = u => intC(u) && D(u).v === 0;
    if (t.f === '+' && a.length === 2) { if (z(a[0])) return a[1]; if (z(a[1])) return a[0]; }
    if (t.f === '-' && a.length === 2 && z(a[1])) return a[0];
    if (t.f === '-' && a.length === 1 && z(a[0])) return Int(0);
    return Cmp(t.f, a);
  }
  function solveBody(prog, gs, steps, k) {
    let changed = false;
    for (let i = 0; i + 1 < gs.length; i++) {
      const gen = generator(prog, gs[i]); if (!gen) continue;
      const t = D(gs[i + 1]); if (keyOf(t) !== '=:=/2') continue;
      const x = gen.x;
      if (gs.slice(0, i).some(g => occurs(x, g))) continue;
      const [e1, e2] = t.a.map(D);
      if (!arith(e1) || !arith(e2)) continue;
      const c1 = coef(e1, x), c2 = coef(e2, x);
      if (Number.isNaN(c1) || Number.isNaN(c2) || Math.abs(c1) + Math.abs(c2) !== 1) continue;
      // every other variable of the test: an integer from an earlier generator or is/2
      const before = gs.slice(0, i);
      const ints = new Set(before.flatMap(g => { const gg = generator(prog, g); if (gg) return [gg.x]; g = D(g); return keyOf(g) === 'is/2' && isV(g.a[0]) ? [D(g.a[0])] : []; }));
      if (!vars(t).filter(v => v !== x).every(v => ints.has(v))) continue;
      // E1 - E2 = s*X + R  =>  X = -s*R;  R = zero(E1) - zero(E2)
      const s = c1 || -c2;
      const R1 = zero(e1, x), R2 = zero(e2, x);
      const S = s === 1 ? Cmp('-', [R2, R1]) : Cmp('-', [R1, R2]);
      const solved = (intC(R1) && D(R1).v === 0) ? (s === 1 ? R2 : Cmp('-', [Int(0), R2])) : (intC(R2) && D(R2).v === 0 && s === -1) ? R1 : S;
      const repl = [Cmp('is', [x, solved]), Cmp('=<', [Int(gen.lo), x]), Cmp('=<', [x, Int(gen.hi)])];
      steps.push({ pred: k, rule: 'solve', proof: 'solve for the last generator: ' + show(gs[i]) + ', ' + show(t) + '  =>  ' + repl.map(g => show(g)).join(', ') + '  (' + show(t) + ' is linear in ' + show(x) + ' with coefficient ' + (s > 0 ? '+1' : '-1') + ' and its other variables are integers bound before; between(' + gen.lo + ', ' + gen.hi + ', ' + show(x) + ') enumerates each integer once, in order, so the one value that satisfies the test is kept if it is in range)' });
      gs.splice(i, 2, ...repl);
      changed = true;
    }
    return changed;
  }

  // ---- 2. accumulate an appended result ----
  function isAppend(prog, k) {
    if (k === 'append/3') return true;
    const cls = prog.preds.get(k); if (!cls || cls.length !== 2 || !k.endsWith('/3')) return false;
    const [b, r] = cls;
    const hb = D(b.head); if (!isTrue(b.body) || !isNil(hb.a[0]) || !isV(hb.a[1]) || D(hb.a[1]) !== D(hb.a[2])) return false;
    const hr = D(r.head); const x = consOf(hr.a[0]), z = consOf(hr.a[2]); const L = D(hr.a[1]);
    if (!x || !z || !isV(x[0]) || !isV(x[1]) || !isV(L) || z[0] !== x[0] || !isV(z[1])) return false;
    const body = flat(r.body); if (body.length !== 1 || keyOf(body[0]) !== k) return false;
    const c = D(body[0]); return D(c.a[0]) === x[1] && D(c.a[1]) === L && D(c.a[2]) === z[1] && new Set([x[0], x[1], L, z[1]]).size === 4;
  }
  function closedList(t) { const out = []; t = D(t); while (t.t === 'c' && t.f === '.' && t.a.length === 2) { out.push(D(t.a[0])); t = D(t.a[1]); } return isNil(t) ? out : null; }
  function accumulate(prog, k, steps) {
    if (!k.endsWith('/2') || prog.dynamic.has(k)) return null;
    const cls = prog.preds.get(k); if (!cls || cls.length !== 2) return null;
    const name = k.slice(0, -2);
    const base = cls.find(c => isTrue(c.body) && isNil(D(c.head).a[0]) && isNil(D(c.head).a[1]));
    const rec = cls.find(c => c !== base); if (!base || !rec || cls.indexOf(base) !== 0) return null;
    const h = D(rec.head); const ht = consOf(h.a[0]); const R = D(h.a[1]);
    if (!ht || !isV(ht[0]) || !isV(ht[1]) || !isV(R) || ht[0] === ht[1] || R === ht[0] || R === ht[1]) return null;
    const [H, T] = ht;
    const body = flat(rec.body); if (body.length !== 2) return null;
    const [call, app] = body.map(D);
    if (keyOf(call) !== k || D(call.a[0]) !== T || !isV(call.a[1])) return null;
    const RT = D(call.a[1]);
    if (!isAppend(prog, keyOf(app)) || D(app.a[0]) !== RT || D(app.a[2]) !== R) return null;
    const E = closedList(app.a[1]);
    if (!E || E.some(e => vars(e).some(v => v !== H)) || [RT, R, T].some(v => occurs(v, app.a[1]))) return null;
    // the clauses
    const acc = name + '__acc', orig = name + '__orig';
    const L = Var('L'), Rr = Var('R'), A = Var('A'), H2 = Var('H'), T2 = Var('T'), R2 = Var('R');
    const sub = new Map([[H, H2]]);
    const copyE = t => { t = D(t); if (t.t === 'v') return sub.get(t) || t; if (t.t === 'c') return Cmp(t.f, t.a.map(copyE)); return t; };
    let accA = A; for (let i = E.length - 1; i >= 0; i--) accA = Cmp('.', [copyE(E[i]), accA]);
    const A2 = Var('A');
    const clauses = [
      Cmp(':-', [Cmp(name, [L, Rr]), Cmp(';', [Cmp('->', [Cmp('is_list', [L]), Cmp(acc, [L, Atom('[]'), Rr])]), Cmp(orig, [L, Rr])])]),
      Cmp(acc, [Atom('[]'), A2, A2]),
      Cmp(':-', [Cmp(acc, [Cmp('.', [H2, T2]), A, R2]), Cmp(acc, [T2, accA, R2])])
    ];
    // the original clauses, renamed (their recursive call too)
    const ren = t => { t = D(t); if (t.t === 'c') { const a = t.a.map(ren); return Cmp(t.f === name && t.a.length === 2 ? orig : t.f, a); } if (t.t === 'a' && t.n === name) return t; return t; };
    for (const c of cls) clauses.push(isTrue(c.body) ? ren(c.head) : Cmp(':-', [ren(c.head), ren(c.body)]));
    steps.push({ pred: k, rule: 'accumulate', proof: 'accumulate the appended result of ' + k + ': p([H|T]) = p(T) ++ ' + show(app.a[1]) + '; with acc(L, A) = p(L) ++ A, acc([], A) = A and acc([H|T], A) = acc(T, ' + show(accA) + ') by the associativity of ++, and p(L) = acc(L, []) for a proper list L; any other L runs ' + k + "'s own clauses (" + orig + ')' });
    return clauses;
  }

  // ---- 3. fuse a map into the fold that reads it ----
  // a goal that is Call itself or a one-clause predicate whose body is just Call (args renamed)
  function unfoldTo(prog, g, want, n) {
    g = D(g);
    if (keyOf(g) === want) return g.a;
    const k = keyOf(g); const cls = k && prog.preds.get(k); if (!cls || cls.length !== 1 || prog.dynamic.has(k)) return null;
    const h = D(cls[0].head), b = D(cls[0].body);
    if (keyOf(b) !== want || !h.a.every(isV) || new Set(h.a.map(D)).size !== h.a.length) return null;
    const m = new Map(h.a.map((v, i) => [D(v), D(g.a[i])]));
    const out = b.a.map(x => { x = D(x); if (x.t === 'v') return m.has(x) ? m.get(x) : null; return vars(x).length ? null : x; });
    return out.every(x => x) ? out : null;
  }
  // F(X, Y) :- Y is E (E's variables among ins)  ->  { params, e }
  function isFn(prog, f, n) {
    f = D(f); if (f.t !== 'a') return null;
    const cls = prog.preds.get(f.n + '/' + n); if (!cls || cls.length !== 1 || prog.dynamic.has(f.n + '/' + n)) return null;
    const h = D(cls[0].head), b = D(cls[0].body);
    if (!h.a.every(isV) || new Set(h.a.map(D)).size !== n || keyOf(b) !== 'is/2' || D(b.a[0]) !== D(h.a[n - 1])) return null;
    const e = D(b.a[1]); const ins = h.a.slice(0, n - 1).map(D);
    if (!vars(e).every(v => ins.includes(v))) return null;
    return { params: h.a.map(D), e };
  }
  function fuseBody(prog, gs, steps, k, extra) {
    let changed = false;
    for (let i = 0; i + 1 < gs.length; i++) {
      const m = unfoldTo(prog, gs[i], 'maplist/3'), f = m && unfoldTo(prog, gs[i + 1], 'foldl/4'); if (!m || !f) continue;
      const [F, L, Dl] = m, [G, D2, A0, S] = f;
      if (!isV(Dl) || D(D2) !== D(Dl) || !isV(S) || D(A0).t !== 'n' || D(L) === D(Dl) || D(S) === D(Dl) || D(S) === D(L)) continue;
      const fF = isFn(prog, F, 2), fG = isFn(prog, G, 3); if (!fF || !fG) continue;
      const name = D(F).n + '__' + D(G).n + '__mapfold';
      if (!extra.has(name)) {
        const X = Var('X'), Xs = Var('Xs'), Y = Var('Y'), Ys = Var('Ys'), B0 = Var('B0'), B1 = Var('B1'), B = Var('B'), A = Var('A');
        const sub = (t, m) => { t = D(t); if (t.t === 'v') return m.get(t) || t; if (t.t === 'c') return Cmp(t.f, t.a.map(u => sub(u, m))); return t; };
        const e1 = sub(fF.e, new Map([[fF.params[0], X]])), e2 = sub(fG.e, new Map([[fG.params[0], Y], [fG.params[1], B0]]));
        extra.set(name, [Cmp(name, [Atom('[]'), Atom('[]'), A, A]),
          Cmp(':-', [Cmp(name, [Cmp('.', [X, Xs]), Cmp('.', [Y, Ys]), B0, B]), conj([Cmp('is', [Y, e1]), Cmp('is', [B1, e2]), Cmp(name, [Xs, Ys, B1, B])])])]);
      }
      const g = Cmp(name, [D(L), D(Dl), D(A0), D(S)]);
      steps.push({ pred: k, rule: 'mapfold', proof: 'fuse the map into the fold: ' + show(gs[i]) + ', ' + show(gs[i + 1]) + '  =>  ' + show(g) + '  (maplist(' + show(F) + ') and foldl(' + show(G) + ') walk the same list; by induction on its length one walk computes both, with the same answers, order and errors, since ' + show(G) + ' is an is/2 on numbers that cannot fail or raise)' });
      gs.splice(i, 2, g); changed = true;
    }
    return changed;
  }
  // a query's goal, fused where rule 3 applies; the new predicates are added to prog
  function fuseQuery(prog, term, steps) {
    const gs = flat(term), extra = new Map();
    if (!fuseBody(prog, gs, steps, 'query', extra)) return term;
    for (const cls of extra.values()) if (!prog.preds.has(keyOf(cls[0]))) for (const c of cls) prog.add(c, null);
    return conj(gs);
  }
  P.fuseQuery = fuseQuery;


  // ---- 4. SUPEROPT: the cheapest proved closed form ----
  // A recurrence  p(B0, V0).  p(N, S) :- N > B0, N1 is N - 1, p(N1, S1), S is S1 + g(N).  (g a polynomial in N)
  // and a sum  aggregate_all(sum(E), between(L, H, I), S)  /  findall(E, between(L, H, I), Es), sum_list(Es, S)
  // /  findall(Q, (between(L, H, I), Q is E), Qs), sum_list(Qs, S)  (E a polynomial in I) are given a closed
  // form, fitted exactly (Newton's forward differences over the rationals) and proved by two polynomial
  // identities, checked by normal form:
  //   recurrence: F(B0) = V0 and F(N) - F(N-1) = g(N), so by induction on N - B0 (it falls by 1 to the base)
  //               p(N, S) <=> S = F(N) for every integer N >= B0, and p fails for integers below B0;
  //   sum:        G(-1) = 0 and G(x) - G(x-1) = e(x), so the sum over [L, H] is G(H) - G(L-1) when H >= L - 1,
  //               and the empty range (H < L) gives 0.
  // The expression is the cheapest equal one in a grammar, found by enumerating expressions by cost (the
  // variable, 1, 2, 3 and the target's coefficients; + and - cost 1, * costs 2; intermediate polynomials of at
  // most the target's degree, with coefficients at most max(3, the largest target coefficient)), each
  // identified by its normal form: the first equal to the target is the cheapest.  At the search bound the
  // Horner form is used and labelled.  The closed form is used only for integers; any other call runs the
  // original clauses, so other arguments behave exactly as before.
  const Q = {
    of: (n, d = 1n) => { n = BigInt(n); d = BigInt(d); if (d < 0n) { n = -n; d = -d; } const g = gcdB(n < 0n ? -n : n, d) || 1n; return { n: n / g, d: d / g }; },
    add: (a, b) => Q.of(a.n * b.d + b.n * a.d, a.d * b.d), sub: (a, b) => Q.of(a.n * b.d - b.n * a.d, a.d * b.d),
    mul: (a, b) => Q.of(a.n * b.n, a.d * b.d), zero: a => a.n === 0n, eq: (a, b) => a.n === b.n && a.d === b.d
  };
  function gcdB(a, b) { while (b) { [a, b] = [b, a % b]; } return a; }
  const pTrim = p => { p = p.slice(); while (p.length && Q.zero(p[p.length - 1])) p.pop(); return p; };
  const pAdd = (a, b) => pTrim(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => Q.add(a[i] || Q.of(0), b[i] || Q.of(0))));
  const pNeg = a => a.map(c => Q.of(-c.n, c.d));
  const pSub = (a, b) => pAdd(a, pNeg(b));
  const pMul = (a, b) => { if (!a.length || !b.length) return []; const r = Array.from({ length: a.length + b.length - 1 }, () => Q.of(0)); a.forEach((x, i) => b.forEach((y, j) => { r[i + j] = Q.add(r[i + j], Q.mul(x, y)); })); return pTrim(r); };
  const pEval = (p, x) => p.reduceRight((acc, c) => Q.add(c, Q.mul(acc, x)), Q.of(0));
  const pShift = (p, k) => p.reduceRight((acc, c) => pAdd([c], pMul(acc, [Q.of(k), Q.of(1)])), []); // p(x + k)
  const pEq = (a, b) => { a = pTrim(a); b = pTrim(b); return a.length === b.length && a.every((c, i) => Q.eq(c, b[i])); };
  // an expression over + - * ^ and integers in the one variable v, as a polynomial; null for anything else
  function polyOf(t, v) {
    t = D(t);
    if (t === v) return [Q.of(0), Q.of(1)];
    if (t.t === 'n') return !t.f ? pTrim([Q.of(t.v)]) : null;
    if (t.t !== 'c') return null;
    if (t.a.length === 1 && t.f === '-') { const a = polyOf(t.a[0], v); return a && pNeg(a); }
    if (t.a.length !== 2) return null;
    if (t.f === '^' || t.f === '**') { const e = D(t.a[1]); const a = polyOf(t.a[0], v); if (!a || e.t !== 'n' || e.f || e.v < 0 || e.v > 8) return null; let r = [Q.of(1)]; for (let i = 0; i < e.v; i++) r = pMul(r, a); return r; }
    const a = polyOf(t.a[0], v), b = polyOf(t.a[1], v); if (!a || !b) return null;
    return t.f === '+' ? pAdd(a, b) : t.f === '-' ? pSub(a, b) : t.f === '*' ? pMul(a, b) : null;
  }
  // a polynomial in two variables would be needed for S1 + g(N); instead: E with S1 = 0, 1, 2 must be g, g + 1, g + 2
  function addend(e, s1, n) {
    const at = k => polyOf(subst(e, new Map([[s1, Int(k)]])), n);
    const g = at(0), g1 = at(1), g2 = at(2);
    return g && g1 && g2 && pEq(pSub(g1, g), [Q.of(1)]) && pEq(pSub(g2, g), [Q.of(2)]) ? g : null;
  }
  function subst(t, m) { t = D(t); if (t.t === 'v') return m.has(t) ? m.get(t) : t; if (t.t === 'c') return Cmp(t.f, t.a.map(u => subst(u, m))); return t; }
  // the polynomial through (x0, ys[0]), (x0 + 1, ys[1]), ...: sum_k diff_k * C(x - x0, k)
  function interp(x0, ys) {
    let p = [], row = ys.slice(), k = 0;
    while (row.length) {
      let b = [Q.of(1)], f = 1n;
      for (let i = 1; i <= k; i++) { b = pMul(b, [Q.of(-x0 - i + 1), Q.of(1)]); f *= BigInt(i); }
      p = pAdd(p, b.map(c => Q.mul(c, Q.of(row[0].n * 1n, row[0].d * f))));
      row = row.slice(1).map((y, i) => Q.sub(y, row[i])); k++;
    }
    return pTrim(p);
  }
  // P = Qi / d with Qi integer coefficients (as BigInt)
  function integral(p) { let d = 1n; for (const c of p) d = d / gcdB(d, c.d) * c.d; return { q: p.map(c => c.n * (d / c.d)), d }; }
  // the search over Number polynomials (coefficients bounded), keyed by their text
  function superopt(target) {
    if (target.length <= 1) return { tree: { c: target.length ? target[0] : 0 }, cost: 0, how: 'optimal' };
    const deg = target.length - 1, bound = Math.max(3, ...target.map(Math.abs));
    const consts = [...new Set([1, 2, 3, ...target.map(Math.abs).filter(c => c > 0 && c <= 20)])];
    const H = horner(target);
    const maxCost = Math.min(H.cost - 1, 14), key = p => p.join(',');
    const trim = p => { p = p.slice(); while (p.length && p[p.length - 1] === 0) p.pop(); return p; };
    const ops = { '+': [1, (a, b) => trim(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] || 0) + (b[i] || 0)))],
      '-': [1, (a, b) => trim(Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] || 0) - (b[i] || 0)))],
      '*': [2, (a, b) => { if (!a.length || !b.length) return []; const r = new Array(a.length + b.length - 1).fill(0); a.forEach((x, i) => b.forEach((y, j) => { r[i + j] += x * y; })); return trim(r); }] };
    const seen = new Set(), levels = [[]];
    const put = (p, tree, lv) => { const k = key(p); if (seen.has(k)) return false; seen.add(k); lv.push([p, tree]); return true; };
    put([0, 1], { x: true }, levels[0]); for (const c of consts) put([c], { c }, levels[0]);
    const tk = key(target); let nodes = 0;
    for (let c = 1; c <= maxCost; c++) {
      const lv = []; levels.push(lv);
      for (const [op, [oc, f]] of Object.entries(ops)) {
        const a = c - oc; if (a < 0) continue;
        for (let ca = 0; ca <= a; ca++) {
          const cb = a - ca; if (op !== '-' && ca > cb) continue;
          for (const [pa, ta] of levels[ca]) for (const [pb, tb] of levels[cb]) {
            const p = f(pa, pb);
            if (p.length - 1 > deg || p.some(x => Math.abs(x) > bound)) continue;
            if (put(p, { op, a: ta, b: tb }, lv) && key(p) === tk) return { tree: { op, a: ta, b: tb }, cost: c, how: 'optimal' };
          }
        }
      }
      nodes += lv.length; if (nodes > 300000) return { tree: H.tree, cost: H.cost, how: 'horner (search complete to cost ' + c + ')' };
    }
    return { tree: H.tree, cost: H.cost, how: 'optimal' };
  }
  function horner(t) {
    const r = t.slice().reverse(); let tree = { c: r[0] }, cost = 0;
    for (const k of r.slice(1)) {
      if (tree.c === 1) tree = { x: true }; else { tree = { op: '*', a: tree, b: { x: true } }; cost += 2; }
      if (k > 0) { tree = { op: '+', a: tree, b: { c: k } }; cost++; } else if (k < 0) { tree = { op: '-', a: tree, b: { c: -k } }; cost++; }
    }
    return { tree, cost };
  }
  const treeTerm = (tr, x) => tr.x ? x : tr.op ? Cmp(tr.op, [treeTerm(tr.a, x), treeTerm(tr.b, x)]) : Int(tr.c);
  // the closed form of the rational polynomial p in x: an expression, its cost and how it was found
  function formula(p, x) {
    const { q, d } = integral(p);
    const safe = q.every(c => c >= -9007199254740991n && c <= 9007199254740991n);
    const r = safe ? superopt(q.map(Number)) : Object.assign(horner(q.map(Number)), { how: 'horner (large coefficients)' });
    const e = treeTerm(r.tree, x);
    return d === 1n ? { e, cost: r.cost, how: r.how } : { e: Cmp('//', [e, Int(d)]), cost: r.cost + 4, how: r.how };
  }
  const pText = p => p.map((c, i) => Q.zero(c) ? null : (c.d === 1n ? String(c.n) : c.n + '/' + c.d) + (i ? '*x' + (i > 1 ? '^' + i : '') : '')).filter(Boolean).join(' + ') || '0';
  const howText = h => h === 'optimal' ? 'the cheapest expression in the search grammar' : 'the Horner form: ' + h;

  // a recurrence: the predicate's new clauses, or null
  function superoptRec(prog, k, steps) {
    if (!k.endsWith('/2') || prog.dynamic.has(k)) return null;
    const cls = prog.preds.get(k); if (!cls || cls.length !== 2) return null;
    const name = k.slice(0, -2);
    const [b, r] = cls; const hb = D(b.head);
    if (!isTrue(b.body) || !intC(hb.a[0]) || !intC(hb.a[1])) return null;
    const B0 = D(hb.a[0]).v, V0 = D(hb.a[1]).v;
    const h = D(r.head); const N = D(h.a[0]), S = D(h.a[1]); if (!isV(N) || !isV(S) || N === S) return null;
    const gs = flat(r.body).map(D); if (gs.length !== 4) return null;
    const isN = t => D(t) === N, isInt = (t, v) => intC(t) && D(t).v === v;
    const guard = g => keyOf(g) === '>/2' && isN(g.a[0]) && isInt(g.a[1], B0) || keyOf(g) === '</2' && isInt(g.a[0], B0) && isN(g.a[1]) ||
      keyOf(g) === '>=/2' && isN(g.a[0]) && isInt(g.a[1], B0 + 1) || keyOf(g) === '=</2' && isInt(g.a[0], B0 + 1) && isN(g.a[1]);
    const gi = gs.findIndex(guard);
    const di = gs.findIndex(g => keyOf(g) === 'is/2' && isV(g.a[0]) && D(g.a[0]) !== S && (e => keyOf(e) === '-/2' && isN(e.a[0]) && isInt(e.a[1], 1) || keyOf(e) === '+/2' && isN(e.a[0]) && isInt(e.a[1], -1))(D(g.a[1])));
    if (gi < 0 || di < 0) return null;
    const N1 = D(gs[di].a[0]);
    const ri = gs.findIndex(g => keyOf(g) === k && D(g.a[0]) === N1 && isV(g.a[1]));
    const si = gs.findIndex(g => keyOf(g) === 'is/2' && D(g.a[0]) === S);
    if (ri < 0 || si < 0 || !(di < ri && ri < si) || new Set([gi, di, ri, si]).size !== 4) return null;
    const S1 = D(gs[ri].a[1]); const E = D(gs[si].a[1]);
    if (!vars(E).every(v => v === S1 || v === N)) return null;
    const g = addend(E, S1, N); if (!g) return null;
    // F through B0 .. B0 + deg(g) + 2; then the proof
    let acc = Q.of(V0); const ys = [acc];
    for (let i = 1; i <= g.length + 1; i++) { acc = Q.add(acc, pEval(g, Q.of(B0 + i))); ys.push(acc); }
    const F = interp(B0, ys);
    if (!Q.eq(pEval(F, Q.of(B0)), Q.of(V0)) || !pEq(pSub(F, pShift(F, -1)), g)) return null;
    const Nv = Var('N'), Sv = Var('S'), fm = formula(F, Nv);
    const so = name + '__so';
    const ren = t => { t = D(t); if (t.t === 'c') return Cmp(t.f === name && t.a.length === 2 ? so : t.f, t.a.map(ren)); return t; };
    const clauses = [Cmp(':-', [Cmp(name, [Nv, Sv]), Cmp(';', [Cmp('->', [Cmp('integer', [Nv]), conj([Cmp('>=', [Nv, Int(B0)]), Cmp('is', [Sv, fm.e])])]), Cmp(so, [Nv, Sv])])])];
    for (const c of cls) clauses.push(isTrue(c.body) ? ren(c.head) : Cmp(':-', [ren(c.head), ren(c.body)]));
    steps.push({ pred: k, rule: 'superopt', proof: 'superoptimise the recurrence ' + k + ' (base ' + name + '(' + B0 + ', ' + V0 + '), step ' + show(gs[si]) + '): closed form F(N) = ' + pText(F) +
      '; proved: F(' + B0 + ') = ' + V0 + ' and F(N) - F(N-1) = the step, as polynomial identities, so by induction on N - ' + B0 + ', ' + name + '(N, S) holds exactly when S = F(N) for every integer N >= ' + B0 + ' and fails below; written ' + show(fm.e) + ', cost ' + fm.cost + ', ' + howText(fm.how) + '; used when integer(N), else ' + so + ' (the original clauses)' });
    return clauses;
  }
  // a sum over between/3 in a body: rewrites gs in place
  function superoptSums(gs, steps, k) {
    let changed = false;
    for (let i = 0; i < gs.length; i++) {
      const g = D(gs[i]); let L, Hh, I, E, S, n = 1;
      if (keyOf(g) === 'aggregate_all/3' && keyOf(g.a[0]) === 'sum/1' && keyOf(g.a[1]) === 'between/3') {
        const bt = D(g.a[1]); [L, Hh, I] = bt.a.map(D); E = D(D(g.a[0]).a[0]); S = D(g.a[2]);
      } else if (keyOf(g) === 'findall/3' && i + 1 < gs.length && keyOf(gs[i + 1]) === 'sum_list/2' && D(D(gs[i + 1]).a[0]) === D(g.a[2]) && isV(g.a[2])) {
        const Es = D(g.a[2]); if (gs.some((u, j) => j !== i && j !== i + 1 && occurs(Es, u))) continue;
        const goal = D(g.a[1]), tmpl = D(g.a[0]); S = D(D(gs[i + 1]).a[1]); n = 2;
        if (keyOf(goal) === 'between/3') { [L, Hh, I] = goal.a.map(D); E = tmpl; }
        else if (keyOf(goal) === ',/2' && keyOf(goal.a[0]) === 'between/3' && keyOf(goal.a[1]) === 'is/2' && D(D(goal.a[1]).a[0]) === tmpl && isV(tmpl)) {
          [L, Hh, I] = D(goal.a[0]).a.map(D); E = D(D(goal.a[1]).a[1]);
        } else continue;
      } else continue;
      if (!isV(I) || !isV(S) || !(isV(L) || intC(L)) || !(isV(Hh) || intC(Hh)) || !vars(E).every(v => v === I)) continue;
      if (occurs(I, Cmp('f', gs.filter((_, j) => j < i || j >= i + n)))) continue;
      const e = polyOf(E, I); if (!e) continue;
      let acc = Q.of(0); const ys = [];
      for (let x = 0; x <= e.length + 1; x++) { acc = Q.add(acc, pEval(e, Q.of(x))); ys.push(acc); }
      const G = interp(0, ys), Gm = pShift(G, -1);
      if (!Q.zero(pEval(G, Q.of(-1))) || !pEq(pSub(G, Gm), e)) continue;
      const X = Var('X'), fm = formula(G, X);
      const eh = subst(fm.e, new Map([[X, Hh]]));
      let el, guard;
      if (intC(L)) { const v = pEval(G, Q.of(D(L).v - 1)); el = Int(v.n); guard = Cmp('integer', [Hh]); }
      else { el = subst(formula(Gm, X).e, new Map([[X, L]])); guard = conj([Cmp('integer', [L]), Cmp('integer', [Hh])]); }
      const orig = conj(gs.slice(i, i + n));
      const diff = intC(el) && D(el).v === 0 ? eh : Cmp('-', [eh, el]);
      const repl = Cmp(';', [Cmp('->', [guard, Cmp(';', [Cmp('->', [Cmp('<', [Hh, L]), Cmp('=', [S, Int(0)])]), Cmp('is', [S, diff])])]), orig]);
      steps.push({ pred: k, rule: 'superopt', proof: 'superoptimise the sum of ' + show(E) + ' over between(' + show(L) + ', ' + show(Hh) + ', ' + show(I) + '): G(x) = ' + pText(G) + '; proved: G(-1) = 0 and G(x) - G(x-1) = ' + show(E) + ' (polynomial identity), so the sum is G(H) - G(L-1) when H >= L - 1 and 0 for an empty range; G written ' + show(fm.e) + ', cost ' + fm.cost + ', ' + howText(fm.how) + '; used when the bounds are integers, else the original goals' });
      gs.splice(i, n, repl); changed = true;
    }
    return changed;
  }
  P.superoptCheck = function (b0, v0, stepText, closedText) { // an independent check of a closed form (no search)
    const t = P.readTerm('f(N, S1, ' + stepText + ', ' + closedText + ')').term; const [N, S1, E, C0] = D(t).a.map(D);
    const g = addend(E, S1, N); if (!g) return false;
    let C = C0, d = 1n; if (keyOf(C0) === '///2' && intC(C0.a[1]) && D(C0.a[1]).v > 0) { C = D(C0.a[0]); d = BigInt(D(C0.a[1]).v); }
    const q = polyOf(C, N); if (!q) return false;
    const F = q.map(c => Q.mul(c, Q.of(1n, d)));
    return Q.eq(pEval(F, Q.of(b0)), Q.of(v0)) && pEq(pSub(F, pShift(F, -1)), g);
  };

  function rewrite(src) {
    let prog;
    try { prog = P.loadProgram(src); } catch (e) { return { text: src, steps: [] }; }
    const steps = [];
    const replaced = new Map(); // key -> clause terms
    const extra = new Map(); // fused predicates (rule 3)
    for (const k of prog.order) {
      const cls = prog.preds.get(k);
      const so = superoptRec(prog, k, steps);
      if (so) { replaced.set(k, so); continue; }
      const acc = accumulate(prog, k, steps);
      if (acc) { replaced.set(k, acc); continue; }
      let changed = false;
      const out = cls.map(c => {
        if (isTrue(c.body)) return c.head;
        const gs = flat(c.body);
        const a = solveBody(prog, gs, steps, k), b = fuseBody(prog, gs, steps, k, extra), c2 = superoptSums(gs, steps, k);
        if (a || b || c2) { changed = true; return Cmp(':-', [c.head, conj(gs)]); }
        return Cmp(':-', [c.head, c.body]);
      });
      if (changed) replaced.set(k, out);
    }
    if (!steps.length) return { text: src, steps };
    // the program again: directives, then each predicate's clauses (rewritten ones as terms)
    const nm = () => { const names = new Map(); return v => { if (v.name && v.name !== '_' && !names.has(v)) { let n = v.name.replace(/^_+/, '') || 'V'; if (!/^[A-Z]/.test(n)) n = 'V' + n; const used = new Set(names.values()); let m = n, i = 1; while (used.has(m)) m = n + (i++); names.set(v, m); } if (!names.has(v)) names.set(v, '_G' + names.size); return names.get(v); }; };
    const lines = prog.directives.map(d => ':- ' + show(d, { quoted: true }) + '.');
    for (const k of prog.order) {
      const cls = replaced.get(k) || prog.preds.get(k).map(c => (isTrue(c.body) ? c.head : Cmp(':-', [c.head, c.body])));
      for (const c of cls) lines.push(show(c, { quoted: true, varName: nm() }) + '.');
    }
    for (const [name, cls] of extra) if (!prog.preds.has(name + '/4')) for (const c of cls) lines.push(show(c, { quoted: true, varName: nm() }) + '.');
    return { text: lines.join('\n') + '\n', steps };
  }

  P.rewrite = rewrite;
})(typeof module !== 'undefined' && module.exports ? (globalThis.PL2D = globalThis.PL2D || {}) : (window.PL2D = window.PL2D || {}));
