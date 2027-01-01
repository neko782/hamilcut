# One step of the player: the certificate survives, whoever gave the advice.

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./KIT.bend as K

# Reading a certificate
# ---------------------

def cert_path(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, c: S.T(P.cert(w, h, head, body, plan)))
  -> S.T(P.path(body, head)):
  K.and_l(P.path(body, head), P.chain(plan, head, P.last(body, head)) && (P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan))), c)

def cert_chain(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, c: S.T(P.cert(w, h, head, body, plan)))
  -> S.T(P.chain(plan, head, P.last(body, head))):
  K.and_l(P.chain(plan, head, P.last(body, head)), P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan)),
    K.and_r(P.path(body, head), P.chain(plan, head, P.last(body, head)) && (P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan))), c))

def cert_rest(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, c: S.T(P.cert(w, h, head, body, plan)))
  -> S.T(P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan))):
  K.and_r(P.chain(plan, head, P.last(body, head)), P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan)),
    K.and_r(P.path(body, head), P.chain(plan, head, P.last(body, head)) && (P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan))), c))

def cert_each(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, c: S.T(P.cert(w, h, head, body, plan)))
  -> S.T(P.each(h, w, head <> body, plan)):
  K.and_l(P.each(h, w, head <> body, plan), P.all_on(w, h, head <> body) && P.all_on(w, h, plan), cert_rest(w, h, head, body, plan, c))

def cert_snake_on(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, c: S.T(P.cert(w, h, head, body, plan)))
  -> S.T(P.all_on(w, h, head <> body)):
  K.and_l(P.all_on(w, h, head <> body), P.all_on(w, h, plan),
    K.and_r(P.each(h, w, head <> body, plan), P.all_on(w, h, head <> body) && P.all_on(w, h, plan), cert_rest(w, h, head, body, plan, c)))

def cert_plan_on(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, c: S.T(P.cert(w, h, head, body, plan)))
  -> S.T(P.all_on(w, h, plan)):
  K.and_r(P.all_on(w, h, head <> body), P.all_on(w, h, plan),
    K.and_r(P.each(h, w, head <> body, plan), P.all_on(w, h, head <> body) && P.all_on(w, h, plan), cert_rest(w, h, head, body, plan, c)))

def cert_make(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>,
  a: S.T(P.path(body, head)), b: S.T(P.chain(plan, head, P.last(body, head))), c: S.T(P.each(h, w, head <> body, plan)),
  d: S.T(P.all_on(w, h, head <> body)), e: S.T(P.all_on(w, h, plan))) -> S.T(P.cert(w, h, head, body, plan)):
  K.and_i(P.path(body, head), P.chain(plan, head, P.last(body, head)) && (P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan))), a,
    K.and_i(P.chain(plan, head, P.last(body, head)), P.each(h, w, head <> body, plan) && (P.all_on(w, h, head <> body) && P.all_on(w, h, plan)), b,
      K.and_i(P.each(h, w, head <> body, plan), P.all_on(w, h, head <> body) && P.all_on(w, h, plan), c,
        K.and_i(P.all_on(w, h, head <> body), P.all_on(w, h, plan), d, e))))

# `each` at one cell
# ------------------

def each_row.pick(-x: Nat, -p: Nat, +y: Nat, +sn: List<&2, S.Cell>, +pl: List<&2, S.Cell>, o: Or({x == p : Nat}, S.T(Nat.is_lt(x, p))),
  now: S.T(P.once(S.Cell{p, y}, sn, pl)), later: S.T(Nat.is_lt(x, p)) -> S.T(P.once(S.Cell{x, y}, sn, pl))) -> S.T(P.once(S.Cell{x, y}, sn, pl)):
  match o:
    case Inl{e}:
      %K.sym(Nat, x, p, e) : S.T(P.once(S.Cell{_, y}, sn, pl))
      now
    case Inr{u}:
      later(u)

def each_row(w: Nat, +x: Nat, +y: Nat, +sn: List<&2, S.Cell>, +pl: List<&2, S.Cell>, +e: S.T(P.each.row(w, y, sn, pl)), lt: S.T(Nat.is_lt(x, w)))
  -> S.T(P.once(S.Cell{x, y}, sn, pl)):
  match w:
    case 0n:
      Empty.absurd(S.T(P.once(S.Cell{x, y}, sn, pl)), K.not_lt_zero(x, lt))
    case 1n++p:
      each_row.pick(x, p, y, sn, pl, K.lt_split(x, p, lt),
        K.and_l(P.once(S.Cell{p, y}, sn, pl), P.each.row(p, y, sn, pl), e),
        u => each_row(p, x, y, sn, pl, K.and_r(P.once(S.Cell{p, y}, sn, pl), P.each.row(p, y, sn, pl), e), u))

def each_at.pick(+w: Nat, +x: Nat, +y: Nat, +q: Nat, +sn: List<&2, S.Cell>, +pl: List<&2, S.Cell>, o: Or({y == q : Nat}, S.T(Nat.is_lt(y, q))),
  now: S.T(P.each.row(w, q, sn, pl)), lt: S.T(Nat.is_lt(x, w)), later: S.T(Nat.is_lt(y, q)) -> S.T(P.once(S.Cell{x, y}, sn, pl))) -> S.T(P.once(S.Cell{x, y}, sn, pl)):
  match o:
    case Inl{e}:
      %K.sym(Nat, y, q, e) : S.T(P.once(S.Cell{x, _}, sn, pl))
      each_row(w, x, q, sn, pl, now, lt)
    case Inr{u}:
      later(u)

def each_at(h: Nat, +w: Nat, +x: Nat, +y: Nat, +sn: List<&2, S.Cell>, +pl: List<&2, S.Cell>, +e: S.T(P.each(h, w, sn, pl)), +lx: S.T(Nat.is_lt(x, w)), ly: S.T(Nat.is_lt(y, h)))
  -> S.T(P.once(S.Cell{x, y}, sn, pl)):
  match h:
    case 0n:
      Empty.absurd(S.T(P.once(S.Cell{x, y}, sn, pl)), K.not_lt_zero(y, ly))
    case 1n++q:
      each_at.pick(w, x, y, q, sn, pl, K.lt_split(y, q, ly),
        K.and_l(P.each.row(w, q, sn, pl), P.each(q, w, sn, pl), e), lx,
        u => each_at(q, w, x, y, sn, pl, K.and_r(P.each.row(w, q, sn, pl), P.each(q, w, sn, pl), e), lx, u))

def once_at(+w: Nat, +h: Nat, c: S.Cell, +sn: List<&2, S.Cell>, +pl: List<&2, S.Cell>, e: S.T(P.each(h, w, sn, pl)), +on: S.T(S.on_board(w, h, c)))
  -> S.T(P.once(c, sn, pl)):
  match c:
    case S.Cell{+x, +y}:
      each_at(h, w, x, y, sn, pl, e, K.and_l(Nat.is_lt(x, w), Nat.is_lt(y, h), on), K.and_r(Nat.is_lt(x, w), Nat.is_lt(y, h), on))

# `each` after following the plan for one step
# --------------------------------------------

def once_next(eats: Bool, +c: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +n: S.Cell, +t: List<&2, S.Cell>)
  -> {Nat.add(P.count(c, head <> body), P.count(c, n <> t))
      == Nat.add(P.count(c, n <> S.kept(eats, head, body)), P.count(c, P.advance(eats, t, P.last(body, head)))) : Nat}:
  match eats:
    case True{}:
      K.trade(S.same(n, c), False{}, P.count(c, head <> body), P.count(c, t))
    case False{}:
      %K.sym(Nat, P.count(c, head <> body), P.bump(S.same(P.last(body, head), c), P.count(c, S.front(body, head))), K.count_front(c, body, head))
        : {Nat.add(_, P.count(c, n <> t)) == Nat.add(P.count(c, n <> S.front(body, head)), P.count(c, List.append(&2, S.Cell, t, [P.last(body, head)]))) : Nat}
      %K.count_snoc(c, t, P.last(body, head))
        : {Nat.add(P.bump(S.same(P.last(body, head), c), P.count(c, S.front(body, head))), P.count(c, n <> t)) == Nat.add(P.count(c, n <> S.front(body, head)), _) : Nat}
      K.trade(S.same(n, c), S.same(P.last(body, head), c), P.count(c, S.front(body, head)), P.count(c, t))

def each_row_next(x: Nat, +eats: Bool, +y: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +n: S.Cell, +t: List<&2, S.Cell>, +e: S.T(P.each.row(x, y, head <> body, n <> t)))
  -> S.T(P.each.row(x, y, n <> S.kept(eats, head, body), P.advance(eats, t, P.last(body, head)))):
  match x:
    case 0n:
      Unit{}
    case 1n++p:
      K.and_i(P.once(S.Cell{p, y}, n <> S.kept(eats, head, body), P.advance(eats, t, P.last(body, head))),
        P.each.row(p, y, n <> S.kept(eats, head, body), P.advance(eats, t, P.last(body, head))),
        (%once_next(eats, S.Cell{p, y}, head, body, n, t) : S.T(Nat.is_eq(_, 1n))
         K.and_l(P.once(S.Cell{p, y}, head <> body, n <> t), P.each.row(p, y, head <> body, n <> t), e)),
        each_row_next(p, eats, y, head, body, n, t, K.and_r(P.once(S.Cell{p, y}, head <> body, n <> t), P.each.row(p, y, head <> body, n <> t), e)))

def each_next(h: Nat, +w: Nat, +eats: Bool, +head: S.Cell, +body: List<&2, S.Cell>, +n: S.Cell, +t: List<&2, S.Cell>, +e: S.T(P.each(h, w, head <> body, n <> t)))
  -> S.T(P.each(h, w, n <> S.kept(eats, head, body), P.advance(eats, t, P.last(body, head)))):
  match h:
    case 0n:
      Unit{}
    case 1n++q:
      K.and_i(P.each.row(w, q, n <> S.kept(eats, head, body), P.advance(eats, t, P.last(body, head))),
        P.each(q, w, n <> S.kept(eats, head, body), P.advance(eats, t, P.last(body, head))),
        each_row_next(w, eats, q, head, body, n, t, K.and_l(P.each.row(w, q, head <> body, n <> t), P.each(q, w, head <> body, n <> t), e)),
        each_next(q, w, eats, head, body, n, t, K.and_r(P.each.row(w, q, head <> body, n <> t), P.each(q, w, head <> body, n <> t), e)))

# The shape of the cycle after one step
# -------------------------------------

def path_front(body: List<&2, S.Cell>, +head: S.Cell, +n: S.Cell, a: S.T(S.touch(n, head)), +p: S.T(P.path(body, head)))
  -> S.T(P.path(S.front(body, head), n)):
  match body:
    case Nil{}:
      Unit{}
    case +x <> +t:
      K.and_i(S.touch(n, head), P.path(S.front(t, x), head), a,
        path_front(t, x, head, K.and_l(S.touch(head, x), P.path(t, x), p), K.and_r(S.touch(head, x), P.path(t, x), p)))

def last_front(body: List<&2, S.Cell>, +head: S.Cell, +n: S.Cell, a: S.T(S.touch(head, n)), +p: S.T(P.path(body, head)))
  -> S.T(S.touch(P.last(body, head), P.last(S.front(body, head), n))):
  match body:
    case Nil{}:
      a
    case +x <> +t:
      last_front(t, x, head, K.touch_sym(head, x, K.and_l(S.touch(head, x), P.path(t, x), p)), K.and_r(S.touch(head, x), P.path(t, x), p))

def chain_snoc(xs: List<&2, S.Cell>, +a: S.Cell, +tip: S.Cell, +z: S.Cell, +c: S.T(P.chain(xs, a, tip)), u: S.T(S.touch(tip, z)))
  -> S.T(P.chain(List.append(&2, S.Cell, xs, [tip]), a, z)):
  match xs:
    case Nil{}:
      K.and_i(S.touch(a, tip), S.touch(tip, z), c, u)
    case +x <> +t:
      K.and_i(S.touch(a, x), P.chain(List.append(&2, S.Cell, t, [tip]), x, z), K.and_l(S.touch(a, x), P.chain(t, x, tip), c),
        chain_snoc(t, x, tip, z, K.and_r(S.touch(a, x), P.chain(t, x, tip), c), u))

def on_front(body: List<&2, S.Cell>, +w: Nat, +h: Nat, +head: S.Cell, +o: S.T(P.all_on(w, h, head <> body)))
  -> S.T(P.all_on(w, h, S.front(body, head))):
  match body:
    case Nil{}:
      Unit{}
    case +x <> +t:
      K.and_i(S.on_board(w, h, head), P.all_on(w, h, S.front(t, x)), K.and_l(S.on_board(w, h, head), P.all_on(w, h, x <> t), o),
        on_front(t, w, h, x, K.and_r(S.on_board(w, h, head), P.all_on(w, h, x <> t), o)))

def on_last(body: List<&2, S.Cell>, +w: Nat, +h: Nat, +head: S.Cell, o: S.T(P.all_on(w, h, head <> body)))
  -> S.T(S.on_board(w, h, P.last(body, head))):
  match body:
    case Nil{}:
      K.and_l(S.on_board(w, h, head), True{}, o)
    case +x <> +t:
      on_last(t, w, h, x, K.and_r(S.on_board(w, h, head), P.all_on(w, h, x <> t), o))

def on_snoc(xs: List<&2, S.Cell>, +w: Nat, +h: Nat, +tip: S.Cell, +o: S.T(P.all_on(w, h, xs)), u: S.T(S.on_board(w, h, tip)))
  -> S.T(P.all_on(w, h, List.append(&2, S.Cell, xs, [tip]))):
  match xs:
    case Nil{}:
      K.and_i(S.on_board(w, h, tip), True{}, u, Unit{})
    case +x <> +t:
      K.and_i(S.on_board(w, h, x), P.all_on(w, h, List.append(&2, S.Cell, t, [tip])), K.and_l(S.on_board(w, h, x), P.all_on(w, h, t), o),
        on_snoc(t, w, h, tip, K.and_r(S.on_board(w, h, x), P.all_on(w, h, t), o), u))

# Following the plan keeps the certificate
# ----------------------------------------

def follow_cert.by(eats: Bool, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +n: S.Cell, +t: List<&2, S.Cell>,
  +go: S.T(S.touch(head, n)), ct: S.T(P.chain(t, n, P.last(body, head))), +pa: S.T(P.path(body, head)), ea: S.T(P.each(h, w, head <> body, n <> t)),
  +so: S.T(P.all_on(w, h, head <> body)), no: S.T(S.on_board(w, h, n)), to: S.T(P.all_on(w, h, t)))
  -> S.T(P.cert(w, h, n, S.kept(eats, head, body), P.advance(eats, t, P.last(body, head)))):
  match eats:
    case True{}:
      cert_make(w, h, n, head <> body, t,
        K.and_i(S.touch(n, head), P.path(body, head), K.touch_sym(head, n, go), pa), ct,
        each_next(h, w, True{}, head, body, n, t, ea),
        K.and_i(S.on_board(w, h, n), P.all_on(w, h, head <> body), no, so), to)
    case False{}:
      cert_make(w, h, n, S.front(body, head), List.append(&2, S.Cell, t, [P.last(body, head)]),
        path_front(body, head, n, K.touch_sym(head, n, go), pa),
        chain_snoc(t, n, P.last(body, head), P.last(S.front(body, head), n), ct, last_front(body, head, n, go, pa)),
        each_next(h, w, False{}, head, body, n, t, ea),
        K.and_i(S.on_board(w, h, n), P.all_on(w, h, S.front(body, head)), no, on_front(body, w, h, head, so)),
        on_snoc(t, w, h, P.last(body, head), to, on_last(body, w, h, head, so)))

def follow_cert(eats: Bool, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +n: S.Cell, +t: List<&2, S.Cell>, +c: S.T(P.cert(w, h, head, body, n <> t)))
  -> S.T(P.cert(w, h, n, S.kept(eats, head, body), P.advance(eats, t, P.last(body, head)))):
  +ch = cert_chain(w, h, head, body, n <> t, c)
  +go = K.and_l(S.touch(head, n), P.chain(t, n, P.last(body, head)), ch)
  +ct = K.and_r(S.touch(head, n), P.chain(t, n, P.last(body, head)), ch)
  +pa = cert_path(w, h, head, body, n <> t, c)
  +ea = cert_each(w, h, head, body, n <> t, c)
  +so = cert_snake_on(w, h, head, body, n <> t, c)
  +po = cert_plan_on(w, h, head, body, n <> t, c)
  +no = K.and_l(S.on_board(w, h, n), P.all_on(w, h, t), po)
  +to = K.and_r(S.on_board(w, h, n), P.all_on(w, h, t), po)
  follow_cert.by(eats, w, h, head, body, n, t, go, ct, pa, ea, so, no, to)

# A certificate makes the move legal
# ----------------------------------

def self_absent.go(b: Bool, n: Nat, -m: Nat, e: {True{} == b : Bool}, o: S.T(Nat.is_eq(Nat.add(P.bump(b, n), m), 1n))) -> S.T(K.is_zero(n)):
  match b n:
    case True{} 0n:
      Unit{}
    case True{} 1n+p:
      o
    case False{} n2:
      Empty.absurd(S.T(K.is_zero(n2)), K.true_false(e))

def self_absent(+to: S.Cell, +stay: List<&2, S.Cell>, -plan: List<&2, S.Cell>, e: {True{} == S.same(to, to) : Bool}, o: S.T(P.once(to, to <> stay, plan)))
  -> S.T(S.absent(to, stay)):
  K.zero_absent(to, stay, self_absent.go(S.same(to, to), P.count(to, stay), P.count(to, plan), e, o))

def legal_ok(+w: Nat, +h: Nat, +head: S.Cell, +to: S.Cell, +stay: List<&2, S.Cell>, +plan: List<&2, S.Cell>, t: S.T(S.touch(head, to)), +c: S.T(P.cert(w, h, to, stay, plan)))
  -> S.T(S.legal(w, h, head, to, stay)):
  +on = K.and_l(S.on_board(w, h, to), P.all_on(w, h, stay), cert_snake_on(w, h, to, stay, plan, c))
  K.and_i(S.touch(head, to), S.free(w, h, to, stay), t,
    K.and_i(S.on_board(w, h, to), S.absent(to, stay), on,
      self_absent(to, stay, plan, K.yes(S.same(to, to), K.same_refl(to)),
        once_at(w, h, to, to <> stay, plan, cert_each(w, h, to, stay, plan, c), on))))

# The next step along the route is certified
# ------------------------------------------

def in_plan(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>,
  c: S.T(P.cert(w, h, head, body, plan)), +f: S.T(S.free(w, h, apple, head <> body))) -> S.T(Nat.is_eq(P.count(apple, plan), 1n)):
  K.zero_add(P.count(apple, head <> body), P.count(apple, plan),
    K.absent_zero(apple, head <> body, K.and_r(S.on_board(w, h, apple), S.absent(apple, head <> body), f)),
    once_at(w, h, apple, head <> body, plan, cert_each(w, h, head, body, plan, c), K.and_l(S.on_board(w, h, apple), S.absent(apple, head <> body), f)))

# what `certified` asks for, by whether the move eats
def parts(+eats: Bool, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, route: P.Route, +to: S.Cell, +next: P.Route) -> Bool:
  S.legal(w, h, head, to, S.kept(eats, head, body))
    && (Nat.is_eq(P.spare(next), P.room(eats, P.spare(route)))
    && (P.small(Nat.mul(h, w), next)
    && P.after(eats, next, w, h, head, body, apple, to)))

def parts_make(+eats: Bool, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  a: S.T(S.legal(w, h, head, to, S.kept(eats, head, body))), b: S.T(Nat.is_eq(P.spare(next), P.room(eats, P.spare(route)))),
  c: S.T(P.small(Nat.mul(h, w), next)), d: S.T(P.after(eats, next, w, h, head, body, apple, to))) -> S.T(parts(eats, w, h, head, body, apple, route, to, next)):
  +ge = P.after(eats, next, w, h, head, body, apple, to)
  +gs = P.small(Nat.mul(h, w), next)
  +gr = Nat.is_eq(P.spare(next), P.room(eats, P.spare(route)))
  K.and_i(S.legal(w, h, head, to, S.kept(eats, head, body)), gr && (gs && ge), a, K.and_i(gr, gs && ge, b, K.and_i(gs, ge, c, d)))

def room_ok(eats: Bool, +t: List<&2, S.Cell>, -tip: S.Cell)
  -> S.T(Nat.is_eq(List.length(&2, S.Cell, P.advance(eats, t, tip)), P.room(eats, 1n+List.length(&2, S.Cell, t)))):
  match eats:
    case True{}:
      K.eq_refl(List.length(&2, S.Cell, t))
    case False{}:
      %K.len_snoc(t, tip) : S.T(Nat.is_eq(_, 1n+List.length(&2, S.Cell, t)))
      K.eq_refl(List.length(&2, S.Cell, t))

def small_ok(eats: Bool, +t: List<&2, S.Cell>, -tip: S.Cell, +n: Nat, l: S.T(Nat.is_le(1n+List.length(&2, S.Cell, t), n)))
  -> S.T(Nat.is_le(List.length(&2, S.Cell, P.advance(eats, t, tip)), n)):
  match eats:
    case True{}:
      K.le_down(List.length(&2, S.Cell, t), n, l)
    case False{}:
      %K.len_snoc(t, tip) : S.T(Nat.is_le(_, n))
      l

def after_cycle(eats: Bool, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +to: S.Cell, +loop: List<&2, S.Cell>,
  c: S.T(P.cert(w, h, to, S.kept(eats, head, body), loop))) -> S.T(P.after(eats, P.Cycle{loop}, w, h, head, body, apple, to)):
  match eats:
    case True{}:
      c
    case False{}:
      c

def follow_ok(route: P.Route, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell,
  +v: S.T(P.valid(w, h, head, body, apple, route)), +f: S.T(S.free(w, h, apple, head <> body)), +l: S.T(P.small(Nat.mul(h, w), route)))
  -> S.T(P.certified(w, h, head, body, apple, route, P.follow(head, body, apple, route))):
  match route:
    case P.Cycle{Nil{}}:
      Empty.absurd(S.T(P.certified(w, h, head, body, apple, P.Cycle{Nil{}}, P.Hint{head, P.Cycle{Nil{}}})), in_plan(w, h, head, body, apple, Nil{}, v, f))
    case P.Cycle{+n <> +t}:
      +eats = S.same(n, apple)
      +next = P.advance(eats, t, P.last(body, head))
      +c = follow_cert(eats, w, h, head, body, n, t, v)
      parts_make(eats, w, h, head, body, apple, P.Cycle{n <> t}, n, P.Cycle{next},
        legal_ok(w, h, head, n, S.kept(eats, head, body), next, K.and_l(S.touch(head, n), P.chain(t, n, P.last(body, head)), cert_chain(w, h, head, body, n <> t, v)), c),
        room_ok(eats, t, P.last(body, head)),
        small_ok(eats, t, P.last(body, head), Nat.mul(h, w), l),
        after_cycle(eats, w, h, head, body, apple, n, next, c))
    case P.Walk{+x, Nil{}, +loop}:
      +go = S.legal(w, h, head, x, head <> body)
      +ce = P.cert(w, h, x, head <> body, loop)
      +r = K.and_r(S.same(x, apple), go && ce, v)
      %K.yes(S.same(x, apple), K.and_l(S.same(x, apple), go && ce, v)) : S.T(parts(_, w, h, head, body, apple, P.Walk{x, Nil{}, loop}, x, P.Cycle{loop}))
      parts_make(True{}, w, h, head, body, apple, P.Walk{x, Nil{}, loop}, x, P.Cycle{loop},
        K.and_l(go, ce, r), K.eq_refl(List.length(&2, S.Cell, loop)),
        K.and_r(Nat.is_le(1n, Nat.mul(h, w)), Nat.is_le(List.length(&2, S.Cell, loop), Nat.mul(h, w)), l),
        K.and_r(go, ce, r))
    case P.Walk{+x, +y <> +t, +loop}:
      +go = S.legal(w, h, head, x, S.front(body, head))
      +on = P.walk(t, y, w, h, x, S.front(body, head), apple, loop)
      +r = K.and_r(Bool.not(S.same(x, apple)), go && on, v)
      +n = List.length(&2, S.Cell, t)
      +len = Nat.is_le(List.length(&2, S.Cell, loop), Nat.mul(h, w))
      %K.no(S.same(x, apple), K.and_l(Bool.not(S.same(x, apple)), go && on, v)) : S.T(parts(_, w, h, head, body, apple, P.Walk{x, y <> t, loop}, x, P.Walk{y, t, loop}))
      parts_make(False{}, w, h, head, body, apple, P.Walk{x, y <> t, loop}, x, P.Walk{y, t, loop},
        K.and_l(go, on, r), K.eq_refl(List.length(&2, S.Cell, loop)),
        K.and_i(Nat.is_le(1n+n, Nat.mul(h, w)), len,
          K.le_down(1n+n, Nat.mul(h, w), K.and_l(Nat.is_le(2n+n, Nat.mul(h, w)), len, l)),
          K.and_r(Nat.is_le(2n+n, Nat.mul(h, w)), len, l)),
        K.and_r(go, on, r))

# Whatever is chosen is certified
# -------------------------------

def choose_ok.if(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +hint: P.Hint, -rest: Unit -> P.Hint,
  ok: Bool, e: {ok == P.certified(w, h, head, body, apple, route, hint) : Bool}, r: S.T(P.certified(w, h, head, body, apple, route, rest(Unit{}))))
  -> S.T(P.certified(w, h, head, body, apple, route, P.choose.if(hint, rest, ok))):
  match ok:
    case True{}:
      %e : S.T(_)
      Unit{}
    case False{}:
      r

def choose_ok(hints: List<&2, P.Hint>, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route,
  f: S.T(P.certified(w, h, head, body, apple, route, P.follow(head, body, apple, route))))
  -> S.T(P.certified(w, h, head, body, apple, route, P.choose(hints, w, h, head, body, apple, route))):
  match hints:
    case Nil{}:
      f
    case +hint <> +t:
      choose_ok.if(w, h, head, body, apple, route, hint, u => P.choose(t, w, h, head, body, apple, route),
        P.certified(w, h, head, body, apple, route, hint), {==}, choose_ok(t, w, h, head, body, apple, route, f))

def decide_ok(patience: Nat, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +hints: List<&2, P.Hint>,
  f: S.T(P.certified(w, h, head, body, apple, route, P.follow(head, body, apple, route))))
  -> S.T(P.certified(w, h, head, body, apple, route, P.decide(patience, w, h, head, body, apple, route, hints))):
  match patience:
    case 0n:
      f
    case 1n+p:
      choose_ok(hints, w, h, head, body, apple, route, f)
