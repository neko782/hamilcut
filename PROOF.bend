# The proofs of LAWS.bend.
#
#   bend PROOF.bend

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./run.bend as R
import ./KIT.bend as K
import ./SPAWN.bend as A
import ./STEP.bend as Q
import ./PROGRESS.bend as G
import ./ZIGZAG.bend as Z
import ./LAWS.bend as Laws

# The invariant
# -------------
# While playing, the route is a certificate and the apple is on a free cell. The
# certificate closes the snake into a Hamiltonian cycle, either now or after a
# legal walk to the apple. A won game has no free cell. A dead one is not sound.

def sound(+w: Nat, +h: Nat, k: Nat, s: P.Player) -> Bool:
  P.Player{game, +route, patience} = s
  match game:
    case S.Playing{+head, +body, +apple}:
      P.valid(w, h, head, body, apple, route)
        && (S.free(w, h, apple, head <> body)
        && (Nat.is_le(patience, k)
        && P.small(Nat.mul(h, w), route)))
    case S.Won{snake}:
      Maybe.is_none(&2, S.Cell, S.first_free(h, w, snake))
    case S.Dead{}:
      False{}

# moves any single apple can take: k on advice, then at most one lap
def per_apple(w: Nat, h: Nat, k: Nat) -> Nat:
  Nat.add(k, Nat.mul(h, w))

# Reading `sound` and `certified`
# -------------------------------

# the four parts of a sound playing state
def tail3(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat) -> Bool:
  S.free(w, h, apple, head <> body) && (Nat.is_le(pat, k) && P.small(Nat.mul(h, w), route))

def s_valid(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat}))) -> S.T(P.valid(w, h, head, body, apple, route)):
  K.and_l(P.valid(w, h, head, body, apple, route), tail3(w, h, k, head, body, apple, route, pat), ok)

def s_free(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat}))) -> S.T(S.free(w, h, apple, head <> body)):
  K.and_l(S.free(w, h, apple, head <> body), Nat.is_le(pat, k) && P.small(Nat.mul(h, w), route),
    K.and_r(P.valid(w, h, head, body, apple, route), tail3(w, h, k, head, body, apple, route, pat), ok))

def s_nums(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat}))) -> S.T(Nat.is_le(pat, k) && P.small(Nat.mul(h, w), route)):
  K.and_r(S.free(w, h, apple, head <> body), Nat.is_le(pat, k) && P.small(Nat.mul(h, w), route),
    K.and_r(P.valid(w, h, head, body, apple, route), tail3(w, h, k, head, body, apple, route, pat), ok))

def s_make(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  c: S.T(P.valid(w, h, head, body, apple, route)), f: S.T(S.free(w, h, apple, head <> body)), p: S.T(Nat.is_le(pat, k)), l: S.T(P.small(Nat.mul(h, w), route)))
  -> S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat})):
  K.and_i(P.valid(w, h, head, body, apple, route), tail3(w, h, k, head, body, apple, route, pat), c,
    K.and_i(S.free(w, h, apple, head <> body), Nat.is_le(pat, k) && P.small(Nat.mul(h, w), route), f,
      K.and_i(Nat.is_le(pat, k), P.small(Nat.mul(h, w), route), p, l)))

# One step, by whether it eats
# ----------------------------
# A hint (to, next) is described by: `eats`, which equals same(to, apple); how
# many cells next spares; that it is small; and that it is a certificate for the
# snake after the move.

# the state after a legal move
def landed(+w: Nat, +h: Nat, +k: Nat, pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, pat: Nat, +to: S.Cell, next: P.Route, +eats: Bool) -> P.Player:
  P.Player{S.land(w, h, pick, to, S.kept(eats, head, body), apple, eats), next, P.rested(eats, k, pat)}

def zero_bump(b: Bool, n: Nat, z: S.T(K.is_zero(P.bump(b, n)))) -> S.T(K.is_zero(n)):
  match b:
    case True{}:
      Empty.absurd(S.T(K.is_zero(n)), z)
    case False{}:
      z

# an uneaten apple is still free
def still_free(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +to: S.Cell,
  e: {False{} == S.same(to, apple) : Bool}, +f: S.T(S.free(w, h, apple, head <> body))) -> S.T(S.free(w, h, apple, to <> S.front(body, head))):
  K.and_i(S.on_board(w, h, apple), S.absent(apple, to <> S.front(body, head)),
    K.and_l(S.on_board(w, h, apple), S.absent(apple, head <> body), f),
    K.zero_absent(apple, to <> S.front(body, head), (%e : S.T(K.is_zero(P.bump(_, P.count(apple, S.front(body, head)))))
     zero_bump(S.same(P.last(body, head), apple), P.count(apple, S.front(body, head)),
       (%K.count_front(apple, body, head) : S.T(K.is_zero(_))
        K.absent_zero(apple, head <> body, K.and_r(S.on_board(w, h, apple), S.absent(apple, head <> body), f)))))))

def rested_le(k: Nat, pat: Nat, +l: S.T(Nat.is_le(pat, k))) -> S.T(Nat.is_le(P.rested(False{}, k, pat), k)):
  match k pat:
    case k2 0n:
      K.le_zero(k2)
    case 0n 1n+p:
      Empty.absurd(S.T(Nat.is_le(p, 0n)), l)
    case 1n++k2 1n++p:
      K.le_up(p, k2, l)

# after eating, the route is a cycle, and that is good for any next apple
def fresh(next: P.Route, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple0: S.Cell, +to: S.Cell, +apple: S.Cell,
  a: S.T(P.after(True{}, next, w, h, head, body, apple0, to))) -> S.T(P.valid(w, h, to, head <> body, apple, next)):
  match next:
    case P.Cycle{loop}:
      a
    case P.Walk{x, t, loop}:
      Empty.absurd(S.T(P.valid(w, h, to, head <> body, apple, P.Walk{x, t, loop})), a)

def sound_serve(m: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +k: Nat, +to: S.Cell, +stay: List<&2, S.Cell>, +next: P.Route,
  c: @+apple: S.Cell -> S.T(P.valid(w, h, to, stay, apple, next)), l: S.T(P.small(Nat.mul(h, w), next)),
  g: S.T(A.good(w, h, to <> stay, m)), a: S.T(A.agree(m, S.first_free(h, w, to <> stay))))
  -> S.T(sound(w, h, k, P.Player{S.serve(to, stay, m), next, k})):
  match m:
    case Some{+apple}:
      s_make(w, h, k, to, stay, apple, next, k, c(apple), g, K.le_refl(k), l)
    case None{}:
      a

def sound_land(eats: Bool, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +pat: Nat,
  +to: S.Cell, +next: P.Route, e: {eats == S.same(to, apple) : Bool},
  +l: S.T(P.small(Nat.mul(h, w), next)), +c: S.T(P.after(eats, next, w, h, head, body, apple, to)),
  f: S.T(S.free(w, h, apple, head <> body)), p: S.T(Nat.is_le(pat, k)))
  -> S.T(sound(w, h, k, landed(w, h, k, pick, head, body, apple, pat, to, next, eats))):
  match eats:
    case True{}:
      sound_serve(S.spawn(w, h, pick, to <> head <> body), w, h, k, to, head <> body, next, +a => fresh(next, w, h, head, body, apple, to, a, c), l,
        A.spawn_good(w, h, pick, to <> head <> body),
        A.spawn_agree(w, h, pick, to <> head <> body))
    case False{}:
      s_make(w, h, k, to, S.front(body, head), apple, next, P.rested(False{}, k, pat), c,
        still_free(w, h, head, body, apple, to, e, f), rested_le(k, pat, p), l)

# Every step lowers the need
# --------------------------

def one_more(+bud2: Nat, +bar: Nat, +m: Nat, l: S.T(Nat.is_le(bud2, bar))) -> S.T(Nat.is_le(Nat.add(bud2, m), Nat.add(bar, m))):
  K.le_add(bud2, bar, m, l)

def need_after(+bar: Nat, +n: Nat, +bud2: Nat, l: S.T(Nat.is_le(bud2, bar)), pos: S.T(Nat.is_le(1n, n)))
  -> S.T(Nat.is_le(Nat.add(bud2, Nat.mul(P.pred(n), bar)), Nat.mul(n, bar))):
  match n:
    case 0n:
      Empty.absurd(S.T(Nat.is_le(Nat.add(bud2, 0n), 0n)), pos)
    case 1n++p:
      one_more(bud2, bar, Nat.mul(p, bar), l)

def need_serve(m: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +k: Nat, +apple0: S.Cell, +route: P.Route, +pat: Nat, +to: S.Cell, +stay: List<&2, S.Cell>, +next: P.Route,
  c: @+apple: S.Cell -> S.T(P.valid(w, h, to, stay, apple, next)), +l: S.T(P.small(Nat.mul(h, w), next)), +r: {P.spare(next) == P.pred(P.spare(route)) : Nat},
  +g: S.T(A.good(w, h, to <> stay, m)))
  -> S.T(Nat.is_le(1n+G.need(Nat.mul(h, w), per_apple(w, h, k), P.Player{S.serve(to, stay, m), next, k}),
       Nat.add(G.budget(Nat.mul(h, w), pat, apple0, route), Nat.mul(P.pred(P.spare(route)), per_apple(w, h, k))))):
  match m:
    case Some{+apple}:
      +bar = per_apple(w, h, k)
      +lap = Nat.mul(h, w)
      +v = c(apple)
      %r : S.T(Nat.is_le(1n+Nat.add(G.budget(lap, k, apple, next), Nat.mul(P.pred(P.spare(next)), bar)), Nat.add(G.budget(lap, pat, apple0, route), Nat.mul(_, bar))))
      K.le_trans(1n+Nat.add(G.budget(lap, k, apple, next), Nat.mul(P.pred(P.spare(next)), bar)), 1n+Nat.mul(P.spare(next), bar),
        Nat.add(G.budget(lap, pat, apple0, route), Nat.mul(P.spare(next), bar)),
        need_after(bar, P.spare(next), G.budget(lap, k, apple, next), G.budget_bar(k, lap, apple, next, G.left_lt(next, w, h, to, stay, apple, v, g, l)),
          G.spare_pos(next, w, h, to, stay, apple, v, g)),
        G.budget_pos(pat, lap, apple0, route, Nat.mul(P.spare(next), bar)))
    case None{}:
      +rest = Nat.mul(P.pred(P.spare(route)), per_apple(w, h, k))
      K.le_trans(1n, 1n+rest, Nat.add(G.budget(Nat.mul(h, w), pat, apple0, route), rest), K.le_zero(rest), G.budget_pos(pat, Nat.mul(h, w), apple0, route, rest))

# what a hint must satisfy, out of patience, to bring the apple closer
def close(pat: Nat, +apple: S.Cell, route: P.Route, hint: P.Hint) -> Bool:
  match pat:
    case 0n:
      G.less(apple, route, hint)
    case 1n+p:
      True{}

def budget_drop.go(b: Bool, -c: Bool, e: {False{} == b : Bool}, w: S.T(b || c)) -> S.T(c):
  match b:
    case True{}:
      Empty.absurd(S.T(c), K.true_false(K.sym(Bool, False{}, True{}, e)))
    case False{}:
      w

# without eating, the budget drops
def budget_drop(pat: Nat, +k: Nat, +lap: Nat, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  e: {False{} == S.same(to, apple) : Bool}, i: S.T(Nat.is_le(1n+G.left(next, apple), lap)), n: S.T(close(pat, apple, route, P.Hint{to, next})))
  -> S.T(Nat.is_le(1n+G.budget(lap, P.rested(False{}, k, pat), apple, next), G.budget(lap, pat, apple, route))):
  match pat:
    case 0n:
      budget_drop.go(S.same(to, apple), Nat.is_le(2n+G.left(next, apple), 1n+G.left(route, apple)), e, n)
    case 1n++p:
      G.budget_bar(p, lap, apple, next, i)

def need_land(eats: Bool, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  +to: S.Cell, +next: P.Route, +e: {eats == S.same(to, apple) : Bool},
  +r: {P.spare(next) == P.room(eats, P.spare(route)) : Nat}, +l: S.T(P.small(Nat.mul(h, w), next)), +c: S.T(P.after(eats, next, w, h, head, body, apple, to)),
  f: S.T(S.free(w, h, apple, head <> body)), n: S.T(close(pat, apple, route, P.Hint{to, next})))
  -> S.T(Nat.is_le(1n+G.need(Nat.mul(h, w), per_apple(w, h, k), landed(w, h, k, pick, head, body, apple, pat, to, next, eats)),
       G.need(Nat.mul(h, w), per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, route, pat}))):
  match eats:
    case True{}:
      need_serve(S.spawn(w, h, pick, to <> head <> body), w, h, k, apple, route, pat, to, head <> body, next,
        +a => fresh(next, w, h, head, body, apple, to, a, c), l, r, A.spawn_good(w, h, pick, to <> head <> body))
    case False{}:
      +bar = per_apple(w, h, k)
      +lap = Nat.mul(h, w)
      +now = G.budget(lap, pat, apple, route)
      %K.sym(Nat, P.spare(next), P.spare(route), r) : S.T(Nat.is_le(1n+Nat.add(G.budget(lap, P.rested(False{}, k, pat), apple, next), Nat.mul(P.pred(_), bar)), Nat.add(now, Nat.mul(P.pred(P.spare(route)), bar))))
      K.le_add(1n+G.budget(lap, P.rested(False{}, k, pat), apple, next), now, Nat.mul(P.pred(P.spare(route)), bar),
        budget_drop(pat, k, lap, apple, route, to, next, e,
          G.left_lt(next, w, h, to, S.front(body, head), apple, c, still_free(w, h, head, body, apple, to, e, f), l), n))

# From hints to steps
# -------------------

# acting on a hint
def act(+w: Nat, +h: Nat, +k: Nat, pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, patience: Nat, hint: P.Hint) -> P.Player:
  P.moved(w, h, pick, S.Playing{head, body, apple}, P.answer(k, apple, patience, hint))

# acting on a certified hint is landing: the move is legal
def act_lands(+w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +pat: Nat, +to: S.Cell, +next: P.Route,
  l: S.T(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body))))
  -> {landed(w, h, k, pick, head, body, apple, pat, to, next, S.same(to, apple)) == act(w, h, k, pick, head, body, apple, pat, P.Hint{to, next}) : P.Player}:
  %K.yes(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body)), l)
    : {landed(w, h, k, pick, head, body, apple, pat, to, next, S.same(to, apple))
       == P.Player{Bool.pick(S.Game, _, S.land(w, h, pick, to, S.kept(S.same(to, apple), head, body), apple, S.same(to, apple)), S.Dead{}), next, P.rested(S.same(to, apple), k, pat)} : P.Player}
  {==}

# the parts of a certified hint
def h_legal(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  c: S.T(P.certified(w, h, head, body, apple, route, P.Hint{to, next}))) -> S.T(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body))):
  K.and_l(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body)), Nat.is_eq(P.spare(next), P.room(S.same(to, apple), P.spare(route))) && (P.small(Nat.mul(h, w), next) && P.after(S.same(to, apple), next, w, h, head, body, apple, to)), c)

def h_rest(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  c: S.T(P.certified(w, h, head, body, apple, route, P.Hint{to, next})))
  -> S.T(Nat.is_eq(P.spare(next), P.room(S.same(to, apple), P.spare(route))) && (P.small(Nat.mul(h, w), next) && P.after(S.same(to, apple), next, w, h, head, body, apple, to))):
  K.and_r(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body)), Nat.is_eq(P.spare(next), P.room(S.same(to, apple), P.spare(route))) && (P.small(Nat.mul(h, w), next) && P.after(S.same(to, apple), next, w, h, head, body, apple, to)), c)

def h_room(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  c: S.T(P.certified(w, h, head, body, apple, route, P.Hint{to, next}))) -> {P.spare(next) == P.room(S.same(to, apple), P.spare(route)) : Nat}:
  K.eq_sound(P.spare(next), P.room(S.same(to, apple), P.spare(route)),
    K.and_l(Nat.is_eq(P.spare(next), P.room(S.same(to, apple), P.spare(route))), P.small(Nat.mul(h, w), next) && P.after(S.same(to, apple), next, w, h, head, body, apple, to), h_rest(w, h, head, body, apple, route, to, next, c)))

def h_small(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  c: S.T(P.certified(w, h, head, body, apple, route, P.Hint{to, next}))) -> S.T(P.small(Nat.mul(h, w), next)):
  K.and_l(P.small(Nat.mul(h, w), next), P.after(S.same(to, apple), next, w, h, head, body, apple, to), K.and_r(Nat.is_eq(P.spare(next), P.room(S.same(to, apple), P.spare(route))), P.small(Nat.mul(h, w), next) && P.after(S.same(to, apple), next, w, h, head, body, apple, to), h_rest(w, h, head, body, apple, route, to, next, c)))

def h_after(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +to: S.Cell, +next: P.Route,
  c: S.T(P.certified(w, h, head, body, apple, route, P.Hint{to, next}))) -> S.T(P.after(S.same(to, apple), next, w, h, head, body, apple, to)):
  K.and_r(P.small(Nat.mul(h, w), next), P.after(S.same(to, apple), next, w, h, head, body, apple, to), K.and_r(Nat.is_eq(P.spare(next), P.room(S.same(to, apple), P.spare(route))), P.small(Nat.mul(h, w), next) && P.after(S.same(to, apple), next, w, h, head, body, apple, to), h_rest(w, h, head, body, apple, route, to, next, c)))

# The two facts about `act`, for a certified hint
# -----------------------------------------------

def act_sound(hint: P.Hint, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  +ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat})), +c: S.T(P.certified(w, h, head, body, apple, route, hint)))
  -> S.T(sound(w, h, k, act(w, h, k, pick, head, body, apple, pat, hint))):
  match hint:
    case P.Hint{+to, +next}:
      %act_lands(w, h, k, pick, head, body, apple, pat, to, next, h_legal(w, h, head, body, apple, route, to, next, c)) : S.T(sound(w, h, k, _))
      sound_land(S.same(to, apple), w, h, k, pick, head, body, apple, pat, to, next, {==},
        h_small(w, h, head, body, apple, route, to, next, c), h_after(w, h, head, body, apple, route, to, next, c),
        s_free(w, h, k, head, body, apple, route, pat, ok),
        K.and_l(Nat.is_le(pat, k), P.small(Nat.mul(h, w), route), s_nums(w, h, k, head, body, apple, route, pat, ok)))

def act_need(hint: P.Hint, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  +ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat})), +c: S.T(P.certified(w, h, head, body, apple, route, hint)),
  q: S.T(close(pat, apple, route, hint)))
  -> S.T(Nat.is_le(1n+G.need(Nat.mul(h, w), per_apple(w, h, k), act(w, h, k, pick, head, body, apple, pat, hint)),
       G.need(Nat.mul(h, w), per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, route, pat}))):
  match hint:
    case P.Hint{+to, +next}:
      %act_lands(w, h, k, pick, head, body, apple, pat, to, next, h_legal(w, h, head, body, apple, route, to, next, c))
        : S.T(Nat.is_le(1n+G.need(Nat.mul(h, w), per_apple(w, h, k), _), G.need(Nat.mul(h, w), per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, route, pat})))
      need_land(S.same(to, apple), w, h, k, pick, head, body, apple, route, pat, to, next, {==},
        h_room(w, h, head, body, apple, route, to, next, c), h_small(w, h, head, body, apple, route, to, next, c), h_after(w, h, head, body, apple, route, to, next, c),
        s_free(w, h, k, head, body, apple, route, pat, ok), q)

# The player's decision is such a hint
# ------------------------------------

def s_small(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat}))) -> S.T(P.small(Nat.mul(h, w), route)):
  K.and_r(Nat.is_le(pat, k), P.small(Nat.mul(h, w), route), s_nums(w, h, k, head, body, apple, route, pat, ok))

def decided(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat, +hints: List<&2, P.Hint>,
  +ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat})))
  -> S.T(P.certified(w, h, head, body, apple, route, P.decide(pat, w, h, head, body, apple, route, hints))):
  Q.decide_ok(pat, w, h, head, body, apple, route, hints,
    Q.follow_ok(route, w, h, head, body, apple, s_valid(w, h, k, head, body, apple, route, pat, ok), s_free(w, h, k, head, body, apple, route, pat, ok), s_small(w, h, k, head, body, apple, route, pat, ok)))

def decided_close(pat: Nat, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +hints: List<&2, P.Hint>,
  v: S.T(P.valid(w, h, head, body, apple, route)), f: S.T(S.free(w, h, apple, head <> body)))
  -> S.T(close(pat, apple, route, P.decide(pat, w, h, head, body, apple, route, hints))):
  match pat:
    case 0n:
      G.less_follow(route, w, h, head, body, apple, v, f)
    case 1n+p:
      Unit{}

def sound_left(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: P.Route, +pat: Nat,
  +ok: S.T(sound(w, h, k, P.Player{S.Playing{head, body, apple}, route, pat}))) -> S.T(Nat.is_le(1n+G.left(route, apple), Nat.mul(h, w))):
  G.left_lt(route, w, h, head, body, apple, s_valid(w, h, k, head, body, apple, route, pat, ok), s_free(w, h, k, head, body, apple, route, pat, ok), s_small(w, h, k, head, body, apple, route, pat, ok))

# Steps
# -----

# whatever the advice and the apple, a step keeps the state sound
def step_sound(+w: Nat, +h: Nat, +k: Nat, turn: P.Turn, s: P.Player, +ok: S.T(sound(w, h, k, s))) -> S.T(sound(w, h, k, P.step(w, h, k, turn, s))):
  match turn s:
    case P.Turn{+hints, +pick} P.Player{S.Playing{+head, +body, +apple}, +route, +pat}:
      act_sound(P.decide(pat, w, h, head, body, apple, route, hints), w, h, k, pick, head, body, apple, route, pat, ok, decided(w, h, k, head, body, apple, route, pat, hints, ok))
    case P.Turn{hints, pick} P.Player{S.Won{x}, route, pat}:
      ok
    case P.Turn{hints, pick} P.Player{S.Dead{}, route, pat}:
      ok

def step_need(+w: Nat, +h: Nat, +k: Nat, turn: P.Turn, s: P.Player, +p: Nat, +ok: S.T(sound(w, h, k, s)), l: S.T(Nat.is_le(G.need(Nat.mul(h, w), per_apple(w, h, k), s), 1n+p)))
  -> S.T(Nat.is_le(G.need(Nat.mul(h, w), per_apple(w, h, k), P.step(w, h, k, turn, s)), p)):
  match turn s:
    case P.Turn{+hints, +pick} P.Player{S.Playing{+head, +body, +apple}, +route, +pat}:
      K.le_trans(1n+G.need(Nat.mul(h, w), per_apple(w, h, k), P.step(w, h, k, P.Turn{hints, pick}, P.Player{S.Playing{head, body, apple}, route, pat})),
        G.need(Nat.mul(h, w), per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, route, pat}), 1n+p,
        act_need(P.decide(pat, w, h, head, body, apple, route, hints), w, h, k, pick, head, body, apple, route, pat, ok, decided(w, h, k, head, body, apple, route, pat, hints, ok),
          decided_close(pat, w, h, head, body, apple, route, hints, s_valid(w, h, k, head, body, apple, route, pat, ok), s_free(w, h, k, head, body, apple, route, pat, ok))), l)
    case P.Turn{hints, pick} P.Player{S.Won{x}, route, pat}:
      K.le_zero(p)
    case P.Turn{hints, pick} P.Player{S.Dead{}, route, pat}:
      K.le_zero(p)

# Whole games
# -----------

def player(m: P.Mind, game: S.Game) -> P.Player:
  P.Mind{route, patience} = m
  P.Player{game, route, patience}

# one step for every turn
def play(turns: List<&2, P.Turn>, +w: Nat, +h: Nat, +k: Nat, s: P.Player) -> P.Player:
  match turns:
    case Nil{}:
      s
    case turn <> t:
      play(t, w, h, k, P.step(w, h, k, turn, s))

def choice_step(c: P.Choice, +t: List<&2, P.Turn>, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +game: S.Game,
  ih: @m: P.Mind -> @g: S.Game -> {Laws.play(t, w, h, k, m, g) == P.game(play(t, w, h, k, player(m, g))) : S.Game})
  -> {Laws.play(t, w, h, k, P.mind(c), S.move(w, h, P.cell(c), pick, game)) == P.game(play(t, w, h, k, P.moved(w, h, pick, game, c))) : S.Game}:
  match c:
    case P.Choice{+to, P.Mind{route, patience}}:
      ih(P.Mind{route, patience}, S.move(w, h, to, pick, game))

# the game of the laws is the game the steps play
def same_play(turns: List<&2, P.Turn>, +w: Nat, +h: Nat, +k: Nat, m: P.Mind, +game: S.Game)
  -> {Laws.play(turns, w, h, k, m, game) == P.game(play(turns, w, h, k, player(m, game))) : S.Game}:
  match turns m:
    case Nil{} P.Mind{route, patience}:
      {==}
    case P.Turn{+hints, +pick} <> +t P.Mind{+route, +patience}:
      choice_step(P.think(w, h, k, hints, P.Mind{route, patience}, game), t, w, h, k, pick, game,
        m2 => +g2 => same_play(t, w, h, k, m2, g2))

def won_full(w: Nat, h: Nat, g: S.Game) -> Bool:
  match g:
    case S.Won{x}:
      Maybe.is_none(&2, S.Cell, S.first_free(h, w, x))
    case S.Playing{head, body, apple}:
      False{}
    case S.Dead{}:
      False{}

def out_of_need(+w: Nat, +h: Nat, +k: Nat, s: P.Player, ok: S.T(sound(w, h, k, s)), l: S.T(Nat.is_le(G.need(Nat.mul(h, w), per_apple(w, h, k), s), 0n)))
  -> S.T(won_full(w, h, P.game(s))):
  match s:
    case P.Player{S.Playing{+head, +body, +apple}, +route, +pat}:
      +rest = Nat.mul(P.pred(P.spare(route)), per_apple(w, h, k))
      K.le_trans(1n+rest, Nat.add(G.budget(Nat.mul(h, w), pat, apple, route), rest), 0n, G.budget_pos(pat, Nat.mul(h, w), apple, route, rest), l)
    case P.Player{S.Won{x}, route, pat}:
      ok
    case P.Player{S.Dead{}, route, pat}:
      ok

def won_covers(+w: Nat, +h: Nat, +c: S.Cell, g: S.Game, ok: S.T(won_full(w, h, g))) -> S.T(S.won_over(w, h, c, g)):
  match g:
    case S.Won{+x}:
      A.none_free(w, h, c, x, ok)
    case S.Playing{head, body, apple}:
      ok
    case S.Dead{}:
      ok

def finish(turns: List<&2, P.Turn>, +w: Nat, +h: Nat, +k: Nat, +c: S.Cell, +s: P.Player, +ok: S.T(sound(w, h, k, s)),
  +l: S.T(Nat.is_le(G.need(Nat.mul(h, w), per_apple(w, h, k), s), List.length(&2, P.Turn, turns))))
  -> S.T(S.won_over(w, h, c, P.game(play(turns, w, h, k, s)))):
  match turns:
    case Nil{}:
      won_covers(w, h, c, P.game(s), out_of_need(w, h, k, s, ok, l))
    case +turn <> +t:
      finish(t, w, h, k, c, P.step(w, h, k, turn, s), step_sound(w, h, k, turn, s, ok), step_need(w, h, k, turn, s, List.length(&2, P.Turn, t), ok, l))

# The opening, and the theorem
# ----------------------------

def zig_short(+a: Nat, +b: Nat) -> S.T(Nat.is_le(1n+G.len(B.zigzag(1n+a, 1n+b)), Nat.mul(B.height(b), B.width(a)))):
  %Z.plan_len(1n+a, b) : S.T(Nat.is_le(1n+G.len(B.zigzag(1n+a, 1n+b)), _))
  K.le_refl(1n+G.len(B.zigzag(1n+a, 1n+b)))

def start_sound(+a: Nat, +b: Nat, +k: Nat, +pick: S.Cell) -> S.T(sound(B.width(a), B.height(b), k, B.start(a, b, k, pick))):
  sound_serve(S.spawn(B.width(a), B.height(b), pick, [B.corner()]), B.width(a), B.height(b), k, B.corner(), Nil{}, P.Cycle{B.zigzag(1n+a, 1n+b)}, +apple => Z.zig_cert(a, b),
    K.le_down(G.len(B.zigzag(1n+a, 1n+b)), Nat.mul(B.height(b), B.width(a)), zig_short(a, b)),
    A.spawn_good(B.width(a), B.height(b), pick, [B.corner()]), A.spawn_agree(B.width(a), B.height(b), pick, [B.corner()]))

def start_need(m: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +route: P.Route, +ok: S.T(sound(w, h, k, P.Player{S.serve(head, body, m), route, k})))
  -> S.T(Nat.is_le(G.need(Nat.mul(h, w), per_apple(w, h, k), P.Player{S.serve(head, body, m), route, k}), Nat.mul(P.spare(route), per_apple(w, h, k)))):
  match m:
    case Some{+apple}:
      need_after(per_apple(w, h, k), P.spare(route), G.budget(Nat.mul(h, w), k, apple, route),
        G.budget_bar(k, Nat.mul(h, w), apple, route, sound_left(w, h, k, head, body, apple, route, k, ok)),
        G.spare_pos(route, w, h, head, body, apple, s_valid(w, h, k, head, body, apple, route, k, ok), s_free(w, h, k, head, body, apple, route, k, ok)))
    case None{}:
      K.le_zero(Nat.mul(P.spare(route), per_apple(w, h, k)))

def plan_bar(+a: Nat, +b: Nat, +bar: Nat) -> {Nat.mul(P.pred(Nat.mul(B.height(b), B.width(a))), bar) == Nat.mul(G.len(B.zigzag(1n+a, 1n+b)), bar) : Nat}:
  %Z.plan_len(1n+a, b) : {Nat.mul(P.pred(_), bar) == Nat.mul(G.len(B.zigzag(1n+a, 1n+b)), bar) : Nat}
  {==}

def pred_sub(n: Nat) -> {P.pred(n) == Nat.sub(n, 1n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      {==}

def steps_win(+a: Nat, +b: Nat, +k: Nat, +pick: S.Cell, +turns: List<&2, P.Turn>,
  enough: S.T(Nat.is_le(Laws.limit(B.width(a), B.height(b), k), List.length(&2, P.Turn, turns))), +c: S.Cell)
  -> S.T(S.won_over(B.width(a), B.height(b), c, P.game(play(turns, B.width(a), B.height(b), k, B.start(a, b, k, pick))))):
  +w = B.width(a)
  +h = B.height(b)
  +s = B.start(a, b, k, pick)
  +bar = per_apple(w, h, k)
  finish(turns, w, h, k, c, s, start_sound(a, b, k, pick),
      K.le_trans(G.need(Nat.mul(h, w), bar, s), Laws.limit(w, h, k), List.length(&2, P.Turn, turns),
        (%pred_sub(Nat.mul(h, w)) : S.T(Nat.is_le(G.need(Nat.mul(h, w), bar, s), Nat.mul(_, bar)))
         %K.sym(Nat, Nat.mul(P.pred(Nat.mul(h, w)), bar), Nat.mul(G.len(B.zigzag(1n+a, 1n+b)), bar), plan_bar(a, b, bar)) : S.T(Nat.is_le(G.need(Nat.mul(h, w), bar, s), _))
         start_need(S.spawn(w, h, pick, [B.corner()]), w, h, k, B.corner(), Nil{}, P.Cycle{B.zigzag(1n+a, 1n+b)}, start_sound(a, b, k, pick))),
        enough))

def Laws.always_wins(a, b, k, pick, turns, enough, c):
  +w = B.width(a)
  +h = B.height(b)
  %K.sym(S.Game, Laws.whole(a, b, k, pick, turns), P.game(play(turns, w, h, k, B.start(a, b, k, pick))), same_play(turns, w, h, k, B.mind(a, b, k), S.start(w, h, pick)))
    : S.T(S.won_over(w, h, c, _))
  steps_win(a, b, k, pick, turns, enough, c)

# The program is one list of turns among the others
# -------------------------------------------------

def program(n: Nat, +w: Nat, +h: Nat, +k: Nat, +smart: Bool, +s: P.Player, +seed: U32) -> List<&2, P.Turn>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      +turn = R.turn(w, h, smart, seed, s)
      turn <> program(p, w, h, k, smart, P.step(w, h, k, turn, s), R.next(seed))

def program_len(n: Nat, +w: Nat, +h: Nat, +k: Nat, +smart: Bool, +s: P.Player, +seed: U32)
  -> {n == List.length(&2, P.Turn, program(n, w, h, k, smart, s, seed)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +t = P.step(w, h, k, R.turn(w, h, smart, seed, s), s)
      %program_len(p, w, h, k, smart, t, R.next(seed)) : {1n+p == 1n+_ : Nat}
      {==}

def ticks_play(n: Nat, +w: Nat, +h: Nat, +k: Nat, +smart: Bool, +s: P.Player, +seed: U32)
  -> {P.game(play(program(n, w, h, k, smart, s, seed), w, h, k, s)) == R.game(R.ticks(n, w, h, k, smart, R.Run{s, seed})) : S.Game}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      ticks_play(p, w, h, k, smart, P.step(w, h, k, R.turn(w, h, smart, seed, s), s), R.next(seed))

def Laws.program_plays(a, b, k, smart, seed, n):
  +w = B.width(a)
  +h = B.height(b)
  +pick = R.draw(seed, B.zigzag(1n+a, 1n+b))
  +s = B.start(a, b, k, pick)
  +turns = program(n, w, h, k, smart, s, R.next(seed))
  (pick, (turns, (program_len(n, w, h, k, smart, s, R.next(seed)),
    (%ticks_play(n, w, h, k, smart, s, R.next(seed)) : {Laws.whole(a, b, k, pick, turns) == _ : S.Game}
     same_play(turns, w, h, k, B.mind(a, b, k), S.start(w, h, pick))))))
