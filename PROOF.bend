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

# The rules
# ---------

def Laws.spawn_is_free_choice(w, h, pick, snake, ok):
  %K.yes(S.free(w, h, pick, snake), ok) : {S.spawn.if(w, h, pick, snake, _) == Some{pick} : Maybe<&2, S.Cell>}
  {==}

def Laws.spawn_is_legal(w, h, pick, snake, apple, e):
  %e : S.T(A.good(w, h, snake, _))
  A.spawn_good(w, h, pick, snake)

# Reading `sound` and `certified`
# -------------------------------

# the four parts of a sound playing state
def tail3(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat) -> Bool:
  S.free(w, h, apple, head <> body) && (Nat.is_le(pat, k) && Nat.is_le(G.len(plan), Nat.mul(h, w)))

def s_cert(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat}))) -> S.T(P.cert(w, h, head, body, plan)):
  K.and_l(P.cert(w, h, head, body, plan), tail3(w, h, k, head, body, apple, plan, pat), ok)

def s_free(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat}))) -> S.T(S.free(w, h, apple, head <> body)):
  K.and_l(S.free(w, h, apple, head <> body), Nat.is_le(pat, k) && Nat.is_le(G.len(plan), Nat.mul(h, w)),
    K.and_r(P.cert(w, h, head, body, plan), tail3(w, h, k, head, body, apple, plan, pat), ok))

def s_nums(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat}))) -> S.T(Nat.is_le(pat, k) && Nat.is_le(G.len(plan), Nat.mul(h, w))):
  K.and_r(S.free(w, h, apple, head <> body), Nat.is_le(pat, k) && Nat.is_le(G.len(plan), Nat.mul(h, w)),
    K.and_r(P.cert(w, h, head, body, plan), tail3(w, h, k, head, body, apple, plan, pat), ok))

def s_make(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  c: S.T(P.cert(w, h, head, body, plan)), f: S.T(S.free(w, h, apple, head <> body)), p: S.T(Nat.is_le(pat, k)), l: S.T(Nat.is_le(G.len(plan), Nat.mul(h, w))))
  -> S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat})):
  K.and_i(P.cert(w, h, head, body, plan), tail3(w, h, k, head, body, apple, plan, pat), c,
    K.and_i(S.free(w, h, apple, head <> body), Nat.is_le(pat, k) && Nat.is_le(G.len(plan), Nat.mul(h, w)), f,
      K.and_i(Nat.is_le(pat, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), p, l)))

def room_pred(plan: List<&2, S.Cell>) -> {S.pred(G.len(plan)) == P.room(True{}, plan) : Nat}:
  match plan:
    case Nil{}:
      {==}
    case x <> t:
      {==}

def room_same(plan: List<&2, S.Cell>) -> {G.len(plan) == P.room(False{}, plan) : Nat}:
  match plan:
    case Nil{}:
      {==}
    case x <> t:
      {==}

def pred_le(n: Nat) -> S.T(Nat.is_le(S.pred(n), n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      K.le_up(p, p, K.le_refl(p))

# One step, by whether it eats
# ----------------------------
# A hint (to, next) is described by: `eats`, which equals same(to, apple); the
# certificate for the snake after the move; and the length of next.

# the state after a legal move
def landed(+w: Nat, +h: Nat, +k: Nat, pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, pat: Nat, +to: S.Cell, next: List<&2, S.Cell>, +eats: Bool) -> P.Player:
  P.Player{S.land(w, h, pick, to, S.kept(eats, head, body), apple, eats), next, P.rested(eats, k, pat)}

def zero_bump(b: Bool, n: Nat, z: S.T(S.is_zero(S.bump(b, n)))) -> S.T(S.is_zero(n)):
  match b:
    case True{}:
      Empty.absurd(S.T(S.is_zero(n)), z)
    case False{}:
      z

# an uneaten apple is still free
def still_free(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +to: S.Cell,
  e: {False{} == S.same(to, apple) : Bool}, +f: S.T(S.free(w, h, apple, head <> body))) -> S.T(S.free(w, h, apple, to <> S.front(body, head))):
  K.and_i(S.on_board(w, h, apple), S.absent(apple, to <> S.front(body, head)),
    K.and_l(S.on_board(w, h, apple), S.absent(apple, head <> body), f),
    (%e : S.T(S.is_zero(S.bump(_, S.count(apple, S.front(body, head)))))
     zero_bump(S.same(P.last(body, head), apple), S.count(apple, S.front(body, head)),
       (%K.count_front(apple, body, head) : S.T(S.is_zero(_))
        K.and_r(S.on_board(w, h, apple), S.absent(apple, head <> body), f)))))

def rested_le(k: Nat, pat: Nat, +l: S.T(Nat.is_le(pat, k))) -> S.T(Nat.is_le(P.rested(False{}, k, pat), k)):
  match k pat:
    case k2 0n:
      K.le_zero(k2)
    case 0n 1n+p:
      Empty.absurd(S.T(Nat.is_le(p, 0n)), l)
    case 1n++k2 1n++p:
      K.le_up(p, k2, l)

def sound_serve(m: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +k: Nat, +to: S.Cell, +stay: List<&2, S.Cell>, +next: List<&2, S.Cell>,
  c: S.T(P.cert(w, h, to, stay, next)), l: S.T(Nat.is_le(G.len(next), Nat.mul(h, w))),
  g: S.T(A.good(w, h, to <> stay, m)), a: S.T(A.agree(m, S.first_free(h, w, to <> stay))))
  -> S.T(Laws.sound(w, h, k, P.Player{S.serve(to, stay, m), next, k})):
  match m:
    case Some{+apple}:
      s_make(w, h, k, to, stay, apple, next, k, c, g, K.le_refl(k), l)
    case None{}:
      a

def sound_land(eats: Bool, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +to: S.Cell, +next: List<&2, S.Cell>, e: {eats == S.same(to, apple) : Bool},
  r: {G.len(next) == P.room(eats, plan) : Nat}, +c: S.T(P.cert(w, h, to, S.kept(eats, head, body), next)),
  f: S.T(S.free(w, h, apple, head <> body)), p: S.T(Nat.is_le(pat, k)), +l: S.T(Nat.is_le(G.len(plan), Nat.mul(h, w))))
  -> S.T(Laws.sound(w, h, k, landed(w, h, k, pick, head, body, apple, pat, to, next, eats))):
  match eats:
    case True{}:
      sound_serve(S.spawn(w, h, pick, to <> head <> body), w, h, k, to, head <> body, next, c,
        (%K.sym(Nat, G.len(next), P.room(True{}, plan), r) : S.T(Nat.is_le(_, Nat.mul(h, w)))
         %room_pred(plan) : S.T(Nat.is_le(_, Nat.mul(h, w)))
         K.le_trans(S.pred(G.len(plan)), G.len(plan), Nat.mul(h, w), pred_le(G.len(plan)), l)),
        A.spawn_good(w, h, pick, to <> head <> body),
        A.spawn_agree(w, h, pick, to <> head <> body))
    case False{}:
      s_make(w, h, k, to, S.front(body, head), apple, next, P.rested(False{}, k, pat), c,
        still_free(w, h, head, body, apple, to, e, f), rested_le(k, pat, p),
        (%K.sym(Nat, G.len(next), P.room(False{}, plan), r) : S.T(Nat.is_le(_, Nat.mul(h, w)))
         %room_same(plan) : S.T(Nat.is_le(_, Nat.mul(h, w)))
         l))

# Every step lowers the need
# --------------------------

def one_more(+bud2: Nat, +bar: Nat, +m: Nat, l: S.T(Nat.is_le(bud2, bar))) -> S.T(Nat.is_le(Nat.add(bud2, m), Nat.add(bar, m))):
  K.le_add(bud2, bar, m, l)

def need_after(+bar: Nat, +n: Nat, +bud2: Nat, l: S.T(Nat.is_le(bud2, bar)), pos: S.T(Nat.is_le(1n, n)))
  -> S.T(Nat.is_le(Nat.add(bud2, Nat.mul(S.pred(n), bar)), Nat.mul(n, bar))):
  match n:
    case 0n:
      Empty.absurd(S.T(Nat.is_le(Nat.add(bud2, 0n), 0n)), pos)
    case 1n++p:
      one_more(bud2, bar, Nat.mul(p, bar), l)

def need_serve(m: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +k: Nat, +apple0: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat, +to: S.Cell, +stay: List<&2, S.Cell>, +next: List<&2, S.Cell>,
  +c: S.T(P.cert(w, h, to, stay, next)), +l: S.T(Nat.is_le(G.len(next), Nat.mul(h, w))), +r: {G.len(next) == S.pred(G.len(plan)) : Nat},
  +g: S.T(A.good(w, h, to <> stay, m)))
  -> S.T(Nat.is_le(1n+G.need(Laws.per_apple(w, h, k), P.Player{S.serve(to, stay, m), next, k}),
       Nat.add(G.budget(pat, apple0, plan), Nat.mul(S.pred(G.len(plan)), Laws.per_apple(w, h, k))))):
  match m:
    case Some{+apple}:
      +bar = Laws.per_apple(w, h, k)
      +i = Q.in_plan(w, h, to, stay, apple, next, c, g)
      %r : S.T(Nat.is_le(1n+Nat.add(G.budget(k, apple, next), Nat.mul(S.pred(G.len(next)), bar)), Nat.add(G.budget(pat, apple0, plan), Nat.mul(_, bar))))
      K.le_trans(1n+Nat.add(G.budget(k, apple, next), Nat.mul(S.pred(G.len(next)), bar)), 1n+Nat.mul(G.len(next), bar),
        Nat.add(G.budget(pat, apple0, plan), Nat.mul(G.len(next), bar)),
        need_after(bar, G.len(next), G.budget(k, apple, next), G.budget_bar(k, apple, next, Nat.mul(h, w), i, l),
          K.le_trans(1n, 1n+G.index(next, apple), G.len(next), K.le_zero(G.index(next, apple)), G.index_lt(next, apple, i))),
        G.budget_pos(pat, apple0, plan, Nat.mul(G.len(next), bar)))
    case None{}:
      K.le_trans(1n, 1n+Nat.mul(S.pred(G.len(plan)), Laws.per_apple(w, h, k)),
        Nat.add(G.budget(pat, apple0, plan), Nat.mul(S.pred(G.len(plan)), Laws.per_apple(w, h, k))),
        K.le_zero(Nat.mul(S.pred(G.len(plan)), Laws.per_apple(w, h, k))),
        G.budget_pos(pat, apple0, plan, Nat.mul(S.pred(G.len(plan)), Laws.per_apple(w, h, k))))

# what a hint must satisfy, out of patience, to bring the apple closer
def close(pat: Nat, +apple: S.Cell, plan: List<&2, S.Cell>, hint: P.Hint) -> Bool:
  match pat:
    case 0n:
      G.less(apple, plan, hint)
    case 1n+p:
      True{}

def budget_drop.go(b: Bool, -c: Bool, e: {False{} == b : Bool}, w: S.T(b || c)) -> S.T(c):
  match b:
    case True{}:
      Empty.absurd(S.T(c), K.true_false(K.sym(Bool, False{}, True{}, e)))
    case False{}:
      w

# without eating, the budget drops
def budget_drop(pat: Nat, +k: Nat, +apple: S.Cell, +plan: List<&2, S.Cell>, +to: S.Cell, +next: List<&2, S.Cell>,
  e: {False{} == S.same(to, apple) : Bool}, r: {G.len(next) == G.len(plan) : Nat}, i: S.T(Nat.is_eq(S.count(apple, next), 1n)),
  n: S.T(close(pat, apple, plan, P.Hint{to, next})))
  -> S.T(Nat.is_le(1n+G.budget(P.rested(False{}, k, pat), apple, next), G.budget(pat, apple, plan))):
  match pat:
    case 0n:
      budget_drop.go(S.same(to, apple), Nat.is_le(1n+G.budget(0n, apple, next), G.budget(0n, apple, plan)), e, n)
    case 1n++p:
      %r : S.T(Nat.is_le(G.budget(p, apple, next), Nat.add(p, _)))
      G.free_less(p, apple, next, i)

def need_land(eats: Bool, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +to: S.Cell, +next: List<&2, S.Cell>, +e: {eats == S.same(to, apple) : Bool},
  +r: {G.len(next) == P.room(eats, plan) : Nat}, +c: S.T(P.cert(w, h, to, S.kept(eats, head, body), next)),
  f: S.T(S.free(w, h, apple, head <> body)), +l: S.T(Nat.is_le(G.len(plan), Nat.mul(h, w))), n: S.T(close(pat, apple, plan, P.Hint{to, next})))
  -> S.T(Nat.is_le(1n+G.need(Laws.per_apple(w, h, k), landed(w, h, k, pick, head, body, apple, pat, to, next, eats)),
       G.need(Laws.per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, plan, pat}))):
  match eats:
    case True{}:
      +r2 = Equal.trans(Nat, G.len(next), P.room(True{}, plan), S.pred(G.len(plan)), r, K.sym(Nat, S.pred(G.len(plan)), P.room(True{}, plan), room_pred(plan)))
      need_serve(S.spawn(w, h, pick, to <> head <> body), w, h, k, apple, plan, pat, to, head <> body, next, c,
        (%K.sym(Nat, G.len(next), S.pred(G.len(plan)), r2) : S.T(Nat.is_le(_, Nat.mul(h, w)))
         K.le_trans(S.pred(G.len(plan)), G.len(plan), Nat.mul(h, w), pred_le(G.len(plan)), l)),
        r2, A.spawn_good(w, h, pick, to <> head <> body))
    case False{}:
      +r2 = Equal.trans(Nat, G.len(next), P.room(False{}, plan), G.len(plan), r, K.sym(Nat, G.len(plan), P.room(False{}, plan), room_same(plan)))
      +bar = Laws.per_apple(w, h, k)
      %K.sym(Nat, G.len(next), G.len(plan), r2) : S.T(Nat.is_le(1n+Nat.add(G.budget(P.rested(False{}, k, pat), apple, next), Nat.mul(S.pred(_), bar)), Nat.add(G.budget(pat, apple, plan), Nat.mul(S.pred(G.len(plan)), bar))))
      K.le_add(1n+G.budget(P.rested(False{}, k, pat), apple, next), G.budget(pat, apple, plan), Nat.mul(S.pred(G.len(plan)), bar),
        budget_drop(pat, k, apple, plan, to, next, e, r2,
          Q.in_plan(w, h, to, S.front(body, head), apple, next, c, still_free(w, h, head, body, apple, to, e, f)), n))

# From hints to steps
# -------------------

# acting on a certified hint is landing: the move is legal
def act_lands(+w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +pat: Nat, +to: S.Cell, +next: List<&2, S.Cell>,
  l: S.T(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body))))
  -> {landed(w, h, k, pick, head, body, apple, pat, to, next, S.same(to, apple)) == P.act(w, h, k, pick, head, body, apple, pat, P.Hint{to, next}) : P.Player}:
  %K.yes(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body)), l)
    : {landed(w, h, k, pick, head, body, apple, pat, to, next, S.same(to, apple))
       == P.Player{S.survive(w, h, pick, to, S.kept(S.same(to, apple), head, body), apple, S.same(to, apple), _), next, P.rested(S.same(to, apple), k, pat)} : P.Player}
  {==}

# the parts of a certified hint
def h_touch(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +to: S.Cell, +next: List<&2, S.Cell>,
  c: S.T(P.certified(w, h, head, body, apple, plan, P.Hint{to, next}))) -> S.T(S.touch(head, to)):
  K.and_l(S.touch(head, to), Nat.is_eq(G.len(next), P.room(S.same(to, apple), plan)) && P.cert(w, h, to, S.kept(S.same(to, apple), head, body), next), c)

def h_room(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +to: S.Cell, +next: List<&2, S.Cell>,
  c: S.T(P.certified(w, h, head, body, apple, plan, P.Hint{to, next}))) -> {G.len(next) == P.room(S.same(to, apple), plan) : Nat}:
  K.eq_sound(G.len(next), P.room(S.same(to, apple), plan),
    K.and_l(Nat.is_eq(G.len(next), P.room(S.same(to, apple), plan)), P.cert(w, h, to, S.kept(S.same(to, apple), head, body), next),
      K.and_r(S.touch(head, to), Nat.is_eq(G.len(next), P.room(S.same(to, apple), plan)) && P.cert(w, h, to, S.kept(S.same(to, apple), head, body), next), c)))

def h_cert(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +to: S.Cell, +next: List<&2, S.Cell>,
  c: S.T(P.certified(w, h, head, body, apple, plan, P.Hint{to, next}))) -> S.T(P.cert(w, h, to, S.kept(S.same(to, apple), head, body), next)):
  K.and_r(Nat.is_eq(G.len(next), P.room(S.same(to, apple), plan)), P.cert(w, h, to, S.kept(S.same(to, apple), head, body), next),
    K.and_r(S.touch(head, to), Nat.is_eq(G.len(next), P.room(S.same(to, apple), plan)) && P.cert(w, h, to, S.kept(S.same(to, apple), head, body), next), c))

# how long the snake is, against a mark m, and how long it may still take to
# pass it
def reached(m: Nat, g: S.Game) -> Bool:
  match g:
    case S.Won{x}:
      True{}
    case S.Playing{head, body, apple}:
      Nat.is_le(m, 1n+G.len(body))
    case S.Dead{}:
      False{}

def wait.if(done: Bool, n: Nat) -> Nat:
  match done:
    case True{}:
      0n
    case False{}:
      n

def wait(+m: Nat, s: P.Player) -> Nat:
  P.Player{game, plan, pat} = s
  match game:
    case S.Playing{head, body, apple}:
      wait.if(Nat.is_lt(m, 1n+G.len(body)), G.budget(pat, apple, plan))
    case S.Won{x}:
      0n
    case S.Dead{}:
      0n

def le_lt_succ(a: Nat, b: Nat, l: S.T(Nat.is_le(a, b))) -> S.T(Nat.is_lt(a, 1n+b)):
  match a b:
    case 0n b2:
      Unit{}
    case 1n+a2 0n:
      Empty.absurd(S.T(Nat.is_lt(1n+a2, 1n)), l)
    case 1n+a2 1n+b2:
      le_lt_succ(a2, b2, l)

def front_len(body: List<&2, S.Cell>, -head: S.Cell) -> {G.len(body) == G.len(S.front(body, head)) : Nat}:
  match body:
    case Nil{}:
      {==}
    case x <> t:
      %front_len(t, x) : {1n+G.len(t) == 1n+_ : Nat}
      {==}

# both halves of "closer to passing m, by one move"
def Closer(+m: Nat, +n: Nat, +t: P.Player) -> Type:
  (S.T(reached(m, P.game(t))) & S.T(Nat.is_le(wait(m, t), n)))

def grow_serve(a: Maybe<&2, S.Cell>, +m: Nat, +n: Nat, +k: Nat, +to: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +next: List<&2, S.Cell>, +l: S.T(Nat.is_le(m, 1n+G.len(body))))
  -> Closer(m, n, P.Player{S.serve(to, head <> body, a), next, k}):
  match a:
    case Some{apple}:
      (K.le_up(m, 1n+G.len(body), l),
       (%K.yes(Nat.is_lt(m, 2n+G.len(body)), le_lt_succ(m, 1n+G.len(body), l)) : S.T(Nat.is_le(wait.if(_, G.budget(k, apple, next)), n))
        K.le_zero(n)))
    case None{}:
      (Unit{}, K.le_zero(n))

def wait_drop(done: Bool, a: Nat, b: Nat, n: Nat, l: S.T(Nat.is_le(1n+a, b)), g: S.T(Nat.is_le(wait.if(done, b), 1n+n))) -> S.T(Nat.is_le(wait.if(done, a), n)):
  match done:
    case True{}:
      K.le_zero(n)
    case False{}:
      K.le_trans(1n+a, b, 1n+n, l, g)

def closer_land(eats: Bool, +m: Nat, +n: Nat, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +to: S.Cell, +next: List<&2, S.Cell>, +e: {eats == S.same(to, apple) : Bool},
  +r: {G.len(next) == P.room(eats, plan) : Nat}, +c: S.T(P.cert(w, h, to, S.kept(eats, head, body), next)),
  f: S.T(S.free(w, h, apple, head <> body)), q: S.T(close(pat, apple, plan, P.Hint{to, next})),
  +l: S.T(Nat.is_le(m, 1n+G.len(body))), +g: S.T(Nat.is_le(wait(m, P.Player{S.Playing{head, body, apple}, plan, pat}), 1n+n)))
  -> Closer(m, n, landed(w, h, k, pick, head, body, apple, pat, to, next, eats)):
  match eats:
    case True{}:
      grow_serve(S.spawn(w, h, pick, to <> head <> body), m, n, k, to, head, body, next, l)
    case False{}:
      +r2 = Equal.trans(Nat, G.len(next), P.room(False{}, plan), G.len(plan), r, K.sym(Nat, G.len(plan), P.room(False{}, plan), room_same(plan)))
      ((%front_len(body, head) : S.T(Nat.is_le(m, 1n+_))
        l),
       (%front_len(body, head) : S.T(Nat.is_le(wait.if(Nat.is_lt(m, 1n+_), G.budget(P.rested(False{}, k, pat), apple, next)), n))
        wait_drop(Nat.is_lt(m, 1n+G.len(body)), G.budget(P.rested(False{}, k, pat), apple, next), G.budget(pat, apple, plan), n,
          budget_drop(pat, k, apple, plan, to, next, e, r2,
            Q.in_plan(w, h, to, S.front(body, head), apple, next, c, still_free(w, h, head, body, apple, to, e, f)), q), g)))

# The three facts about `act`, for a certified hint that is also `close`
# ----------------------------------------------------------------------

def act_legal(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +to: S.Cell, +next: List<&2, S.Cell>,
  +c: S.T(P.certified(w, h, head, body, apple, plan, P.Hint{to, next}))) -> S.T(S.legal(w, h, head, to, S.kept(S.same(to, apple), head, body))):
  Q.legal_ok(w, h, head, to, S.kept(S.same(to, apple), head, body), next, h_touch(w, h, head, body, apple, plan, to, next, c), h_cert(w, h, head, body, apple, plan, to, next, c))

def act_sound(hint: P.Hint, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat})), +c: S.T(P.certified(w, h, head, body, apple, plan, hint)))
  -> S.T(Laws.sound(w, h, k, P.act(w, h, k, pick, head, body, apple, pat, hint))):
  match hint:
    case P.Hint{+to, +next}:
      +nums = s_nums(w, h, k, head, body, apple, plan, pat, ok)
      %act_lands(w, h, k, pick, head, body, apple, pat, to, next, act_legal(w, h, head, body, apple, plan, to, next, c)) : S.T(Laws.sound(w, h, k, _))
      sound_land(S.same(to, apple), w, h, k, pick, head, body, apple, plan, pat, to, next, {==},
        h_room(w, h, head, body, apple, plan, to, next, c), h_cert(w, h, head, body, apple, plan, to, next, c),
        s_free(w, h, k, head, body, apple, plan, pat, ok),
        K.and_l(Nat.is_le(pat, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), nums), K.and_r(Nat.is_le(pat, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), nums))

def act_need(hint: P.Hint, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat})), +c: S.T(P.certified(w, h, head, body, apple, plan, hint)),
  q: S.T(close(pat, apple, plan, hint)))
  -> S.T(Nat.is_le(1n+G.need(Laws.per_apple(w, h, k), P.act(w, h, k, pick, head, body, apple, pat, hint)),
       G.need(Laws.per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, plan, pat}))):
  match hint:
    case P.Hint{+to, +next}:
      %act_lands(w, h, k, pick, head, body, apple, pat, to, next, act_legal(w, h, head, body, apple, plan, to, next, c))
        : S.T(Nat.is_le(1n+G.need(Laws.per_apple(w, h, k), _), G.need(Laws.per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, plan, pat})))
      need_land(S.same(to, apple), w, h, k, pick, head, body, apple, plan, pat, to, next, {==},
        h_room(w, h, head, body, apple, plan, to, next, c), h_cert(w, h, head, body, apple, plan, to, next, c),
        s_free(w, h, k, head, body, apple, plan, pat, ok),
        K.and_r(Nat.is_le(pat, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), s_nums(w, h, k, head, body, apple, plan, pat, ok)), q)

def act_closer(hint: P.Hint, +m: Nat, +n: Nat, +w: Nat, +h: Nat, +k: Nat, +pick: S.Cell, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat})), +c: S.T(P.certified(w, h, head, body, apple, plan, hint)),
  q: S.T(close(pat, apple, plan, hint)), l: S.T(Nat.is_le(m, 1n+G.len(body))), g: S.T(Nat.is_le(wait(m, P.Player{S.Playing{head, body, apple}, plan, pat}), 1n+n)))
  -> Closer(m, n, P.act(w, h, k, pick, head, body, apple, pat, hint)):
  match hint:
    case P.Hint{+to, +next}:
      %act_lands(w, h, k, pick, head, body, apple, pat, to, next, act_legal(w, h, head, body, apple, plan, to, next, c)) : Closer(m, n, _)
      closer_land(S.same(to, apple), m, n, w, h, k, pick, head, body, apple, plan, pat, to, next, {==},
        h_room(w, h, head, body, apple, plan, to, next, c), h_cert(w, h, head, body, apple, plan, to, next, c),
        s_free(w, h, k, head, body, apple, plan, pat, ok), q, l, g)

# The player's decision is such a hint
# ------------------------------------

def decided(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat, +hints: List<&2, P.Hint>,
  +ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat})))
  -> S.T(P.certified(w, h, head, body, apple, plan, P.decide(pat, w, h, head, body, apple, plan, hints))):
  +c = s_cert(w, h, k, head, body, apple, plan, pat, ok)
  Q.decide_ok(pat, w, h, head, body, apple, plan, hints,
    Q.follow_ok(plan, w, h, head, body, apple, c, Q.in_plan(w, h, head, body, apple, plan, c, s_free(w, h, k, head, body, apple, plan, pat, ok))))

def decided_close(pat: Nat, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +hints: List<&2, P.Hint>,
  i: S.T(Nat.is_eq(S.count(apple, plan), 1n)))
  -> S.T(close(pat, apple, plan, P.decide(pat, w, h, head, body, apple, plan, hints))):
  match pat:
    case 0n:
      G.less_follow(plan, head, body, apple, i)
    case 1n+p:
      Unit{}

def sound_in(+w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +plan: List<&2, S.Cell>, +pat: Nat,
  +ok: S.T(Laws.sound(w, h, k, P.Player{S.Playing{head, body, apple}, plan, pat}))) -> S.T(Nat.is_eq(S.count(apple, plan), 1n)):
  Q.in_plan(w, h, head, body, apple, plan, s_cert(w, h, k, head, body, apple, plan, pat, ok), s_free(w, h, k, head, body, apple, plan, pat, ok))

# Steps
# -----

def Laws.step_sound(w, h, k, turn, s, ok):
  match turn s:
    case P.Turn{+hints, +pick} P.Player{S.Playing{+head, +body, +apple}, +plan, +pat}:
      act_sound(P.decide(pat, w, h, head, body, apple, plan, hints), w, h, k, pick, head, body, apple, plan, pat, ok, decided(w, h, k, head, body, apple, plan, pat, hints, ok))
    case P.Turn{hints, pick} P.Player{S.Won{x}, plan, pat}:
      ok
    case P.Turn{hints, pick} P.Player{S.Dead{}, plan, pat}:
      ok

def sound_alive(+w: Nat, +h: Nat, +k: Nat, s: P.Player, ok: S.T(Laws.sound(w, h, k, s))) -> S.T(S.alive(P.game(s))):
  match s:
    case P.Player{S.Playing{head, body, apple}, plan, pat}:
      Unit{}
    case P.Player{S.Won{x}, plan, pat}:
      Unit{}
    case P.Player{S.Dead{}, plan, pat}:
      ok

def Laws.step_survives(w, h, k, turn, s, ok):
  sound_alive(w, h, k, P.step(w, h, k, turn, s), Laws.step_sound(w, h, k, turn, s, ok))

def step_need(+w: Nat, +h: Nat, +k: Nat, turn: P.Turn, s: P.Player, +p: Nat, +ok: S.T(Laws.sound(w, h, k, s)), l: S.T(Nat.is_le(G.need(Laws.per_apple(w, h, k), s), 1n+p)))
  -> S.T(Nat.is_le(G.need(Laws.per_apple(w, h, k), P.step(w, h, k, turn, s)), p)):
  match turn s:
    case P.Turn{+hints, +pick} P.Player{S.Playing{+head, +body, +apple}, +plan, +pat}:
      K.le_trans(1n+G.need(Laws.per_apple(w, h, k), P.step(w, h, k, P.Turn{hints, pick}, P.Player{S.Playing{head, body, apple}, plan, pat})),
        G.need(Laws.per_apple(w, h, k), P.Player{S.Playing{head, body, apple}, plan, pat}), 1n+p,
        act_need(P.decide(pat, w, h, head, body, apple, plan, hints), w, h, k, pick, head, body, apple, plan, pat, ok, decided(w, h, k, head, body, apple, plan, pat, hints, ok),
          decided_close(pat, w, h, head, body, apple, plan, hints, sound_in(w, h, k, head, body, apple, plan, pat, ok))), l)
    case P.Turn{hints, pick} P.Player{S.Won{x}, plan, pat}:
      K.le_zero(p)
    case P.Turn{hints, pick} P.Player{S.Dead{}, plan, pat}:
      K.le_zero(p)

def step_closer(+m: Nat, +w: Nat, +h: Nat, +k: Nat, turn: P.Turn, s: P.Player, +p: Nat, +ok: S.T(Laws.sound(w, h, k, s)), r: S.T(reached(m, P.game(s))), l: S.T(Nat.is_le(wait(m, s), 1n+p)))
  -> Closer(m, p, P.step(w, h, k, turn, s)):
  match turn s:
    case P.Turn{+hints, +pick} P.Player{S.Playing{+head, +body, +apple}, +plan, +pat}:
      act_closer(P.decide(pat, w, h, head, body, apple, plan, hints), m, p, w, h, k, pick, head, body, apple, plan, pat, ok, decided(w, h, k, head, body, apple, plan, pat, hints, ok),
        decided_close(pat, w, h, head, body, apple, plan, hints, sound_in(w, h, k, head, body, apple, plan, pat, ok)), r, l)
    case P.Turn{hints, pick} P.Player{S.Won{x}, plan, pat}:
      (Unit{}, K.le_zero(p))
    case P.Turn{hints, pick} P.Player{S.Dead{}, plan, pat}:
      Empty.absurd(Closer(m, p, P.Player{S.Dead{}, plan, pat}), ok)

# Whole games
# -----------

# what holds of `go` on every answer holds of `play.turn`
def each_turn(-p: Nat, answer: P.Turn & P.World(p), -go: P.Turn -> P.World(p) -> P.Player, -Q: P.Player -> Type,
  f: @turn: P.Turn -> @rest: P.World(p) -> Q(go(turn, rest))) -> Q(P.play.turn(p, answer, go)):
  match answer:
    case (turn, rest):
      f(turn, rest)

def won_full(w: Nat, h: Nat, g: S.Game) -> Bool:
  match g:
    case S.Won{x}:
      Maybe.is_none(&2, S.Cell, S.first_free(h, w, x))
    case S.Playing{head, body, apple}:
      False{}
    case S.Dead{}:
      False{}

def out_of_need(+w: Nat, +h: Nat, +k: Nat, s: P.Player, ok: S.T(Laws.sound(w, h, k, s)), l: S.T(Nat.is_le(G.need(Laws.per_apple(w, h, k), s), 0n)))
  -> S.T(won_full(w, h, P.game(s))):
  match s:
    case P.Player{S.Playing{+head, +body, +apple}, +plan, +pat}:
      +rest = Nat.mul(S.pred(G.len(plan)), Laws.per_apple(w, h, k))
      K.le_trans(1n+rest, Nat.add(G.budget(pat, apple, plan), rest), 0n, G.budget_pos(pat, apple, plan, rest), l)
    case P.Player{S.Won{x}, plan, pat}:
      ok
    case P.Player{S.Dead{}, plan, pat}:
      ok

def won_covers(+w: Nat, +h: Nat, +c: S.Cell, g: S.Game, ok: S.T(won_full(w, h, g))) -> S.T(S.won_over(w, h, c, g)):
  match g:
    case S.Won{+x}:
      A.none_free(w, h, c, x, ok)
    case S.Playing{head, body, apple}:
      ok
    case S.Dead{}:
      ok

def finish(n: Nat, +w: Nat, +h: Nat, +k: Nat, +c: S.Cell, world: P.World(n), +s: P.Player, +ok: S.T(Laws.sound(w, h, k, s)), +l: S.T(Nat.is_le(G.need(Laws.per_apple(w, h, k), s), n)))
  -> S.T(S.won_over(w, h, c, P.game(P.play(n, w, h, k, world, s)))):
  match n:
    case 0n:
      won_covers(w, h, c, P.game(s), out_of_need(w, h, k, s, ok, l))
    case 1n++p:
      each_turn(p, world(s), turn => rest => P.play(p, w, h, k, rest, P.step(w, h, k, turn, s)), t => S.T(S.won_over(w, h, c, P.game(t))),
        +turn => rest => finish(p, w, h, k, c, rest, P.step(w, h, k, turn, s), Laws.step_sound(w, h, k, turn, s, ok), step_need(w, h, k, turn, s, p, ok, l)))

def waited.if(b: Bool, +n: Nat, l: S.T(Nat.is_le(wait.if(b, 1n+n), 0n))) -> S.T(b):
  match b:
    case True{}:
      Unit{}
    case False{}:
      l

def waited(+m: Nat, s: P.Player, r: S.T(reached(m, P.game(s))), l: S.T(Nat.is_le(wait(m, s), 0n))) -> S.T(Laws.fed(m, P.game(s))):
  match s:
    case P.Player{S.Playing{head, +body, +apple}, +plan, 0n}:
      waited.if(Nat.is_lt(m, 1n+G.len(body)), G.index(plan, apple), l)
    case P.Player{S.Playing{head, +body, +apple}, +plan, 1n++p}:
      waited.if(Nat.is_lt(m, 1n+G.len(body)), Nat.add(p, G.len(plan)), l)
    case P.Player{S.Won{x}, plan, pat}:
      Unit{}
    case P.Player{S.Dead{}, plan, pat}:
      r

def closer_then(-m: Nat, -p: Nat, -t: P.Player, -Z: Type, c: Closer(m, p, t), f: S.T(reached(m, P.game(t))) -> S.T(Nat.is_le(wait(m, t), p)) -> Z) -> Z:
  match c:
    case (a, b):
      f(a, b)

def eat_soon(n: Nat, +m: Nat, +w: Nat, +h: Nat, +k: Nat, world: P.World(n), +s: P.Player, +ok: S.T(Laws.sound(w, h, k, s)), +r: S.T(reached(m, P.game(s))), +l: S.T(Nat.is_le(wait(m, s), n)))
  -> S.T(Laws.fed(m, P.game(P.play(n, w, h, k, world, s)))):
  match n:
    case 0n:
      waited(m, s, r, l)
    case 1n++p:
      each_turn(p, world(s), turn => rest => P.play(p, w, h, k, rest, P.step(w, h, k, turn, s)), t => S.T(Laws.fed(m, P.game(t))),
        +turn => rest => closer_then(m, p, P.step(w, h, k, turn, s), S.T(Laws.fed(m, P.game(P.play(p, w, h, k, rest, P.step(w, h, k, turn, s))))),
          step_closer(m, w, h, k, turn, s, p, ok, r, l),
          a => b => eat_soon(p, m, w, h, k, rest, P.step(w, h, k, turn, s), Laws.step_sound(w, h, k, turn, s, ok), a, b)))

def wait_le(b: Bool, n: Nat, m: Nat, l: S.T(Nat.is_le(n, m))) -> S.T(Nat.is_le(wait.if(b, n), m)):
  match b:
    case True{}:
      K.le_zero(m)
    case False{}:
      l

# no budget is above one bar
def budget_any(pat: Nat, +k: Nat, +apple: S.Cell, +plan: List<&2, S.Cell>, +n: Nat, i: S.T(Nat.is_eq(S.count(apple, plan), 1n)), l: S.T(Nat.is_le(G.len(plan), n)), +p: S.T(Nat.is_le(pat, k)))
  -> S.T(Nat.is_le(G.budget(pat, apple, plan), Nat.add(k, n))):
  +q = pat
  K.le_trans(G.budget(q, apple, plan), Nat.add(q, n), Nat.add(k, n), G.budget_bar(q, apple, plan, n, i, l), K.le_add(q, k, n, p))

def start_wait(+w: Nat, +h: Nat, +k: Nat, s: P.Player, +ok: S.T(Laws.sound(w, h, k, s)))
  -> Closer(S.size(P.game(s)), Laws.per_apple(w, h, k), s):
  match s:
    case P.Player{S.Playing{+head, +body, +apple}, +plan, +pat}:
      +nums = s_nums(w, h, k, head, body, apple, plan, pat, ok)
      (K.le_refl(1n+G.len(body)),
       wait_le(Nat.is_lt(1n+G.len(body), 1n+G.len(body)), G.budget(pat, apple, plan), Laws.per_apple(w, h, k),
         budget_any(pat, k, apple, plan, Nat.mul(h, w), sound_in(w, h, k, head, body, apple, plan, pat, ok),
           K.and_r(Nat.is_le(pat, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), nums), K.and_l(Nat.is_le(pat, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), nums))))
    case P.Player{S.Won{x}, plan, pat}:
      (Unit{}, K.le_zero(Laws.per_apple(w, h, k)))
    case P.Player{S.Dead{}, +plan, +pat}:
      Empty.absurd(Closer(0n, Laws.per_apple(w, h, k), P.Player{S.Dead{}, plan, pat}), ok)

def Laws.apple_in_time(w, h, k, s, world, ok):
  closer_then(S.size(P.game(s)), Laws.per_apple(w, h, k), s, S.T(Laws.fed(S.size(P.game(s)), P.game(P.play(Laws.per_apple(w, h, k), w, h, k, world, s)))),
    start_wait(w, h, k, s, ok),
    r => l => eat_soon(Laws.per_apple(w, h, k), S.size(P.game(s)), w, h, k, world, s, ok, r, l))

# The opening, and the theorem
# ----------------------------

def zig_short(+a: Nat, +b: Nat) -> S.T(Nat.is_le(1n+G.len(B.zigzag(1n+a, 1n+b)), Nat.mul(B.height(b), B.width(a)))):
  %Z.plan_len(1n+a, b) : S.T(Nat.is_le(1n+G.len(B.zigzag(1n+a, 1n+b)), _))
  K.le_refl(1n+G.len(B.zigzag(1n+a, 1n+b)))

def Laws.start_sound(a, b, k, pick):
  sound_serve(S.spawn(B.width(a), B.height(b), pick, [B.corner()]), B.width(a), B.height(b), k, B.corner(), Nil{}, B.zigzag(1n+a, 1n+b), Z.zig_cert(a, b),
    K.le_down(G.len(B.zigzag(1n+a, 1n+b)), Nat.mul(B.height(b), B.width(a)), zig_short(a, b)),
    A.spawn_good(B.width(a), B.height(b), pick, [B.corner()]), A.spawn_agree(B.width(a), B.height(b), pick, [B.corner()]))

def start_need(m: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +k: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>, +ok: S.T(Laws.sound(w, h, k, P.Player{S.serve(head, body, m), plan, k})))
  -> S.T(Nat.is_le(G.need(Laws.per_apple(w, h, k), P.Player{S.serve(head, body, m), plan, k}), Nat.mul(G.len(plan), Laws.per_apple(w, h, k)))):
  match m:
    case Some{+apple}:
      +i = sound_in(w, h, k, head, body, apple, plan, k, ok)
      need_after(Laws.per_apple(w, h, k), G.len(plan), G.budget(k, apple, plan),
        G.budget_bar(k, apple, plan, Nat.mul(h, w), i, K.and_r(Nat.is_le(k, k), Nat.is_le(G.len(plan), Nat.mul(h, w)), s_nums(w, h, k, head, body, apple, plan, k, ok))),
        K.le_trans(1n, 1n+G.index(plan, apple), G.len(plan), K.le_zero(G.index(plan, apple)), G.index_lt(plan, apple, i)))
    case None{}:
      K.le_zero(Nat.mul(G.len(plan), Laws.per_apple(w, h, k)))

def plan_bar(+a: Nat, +b: Nat, +bar: Nat) -> {Nat.mul(S.pred(Nat.mul(B.height(b), B.width(a))), bar) == Nat.mul(G.len(B.zigzag(1n+a, 1n+b)), bar) : Nat}:
  %Z.plan_len(1n+a, b) : {Nat.mul(S.pred(_), bar) == Nat.mul(G.len(B.zigzag(1n+a, 1n+b)), bar) : Nat}
  {==}

def Laws.always_wins(a, b, k, pick, n, enough, world, c):
  +w = B.width(a)
  +h = B.height(b)
  +s = B.start(a, b, k, pick)
  +bar = Laws.per_apple(w, h, k)
  finish(n, w, h, k, c, world, s, Laws.start_sound(a, b, k, pick),
      K.le_trans(G.need(bar, s), Laws.per_game(w, h, k), n,
        (%K.sym(Nat, Nat.mul(S.pred(Nat.mul(h, w)), bar), Nat.mul(G.len(B.zigzag(1n+a, 1n+b)), bar), plan_bar(a, b, bar)) : S.T(Nat.is_le(G.need(bar, s), _))
         start_need(S.spawn(w, h, pick, [B.corner()]), w, h, k, B.corner(), Nil{}, B.zigzag(1n+a, 1n+b), Laws.start_sound(a, b, k, pick))),
        enough))

# The program is one opponent among the others
# --------------------------------------------

def program(n: Nat, +smart: Bool, +seed: U32) -> P.World(n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +s => (R.turn(smart, seed, s), program(p, smart, R.next(seed)))

def ticks_play(n: Nat, +w: Nat, +h: Nat, +k: Nat, +smart: Bool, +s: P.Player, +seed: U32)
  -> {P.game(P.play(n, w, h, k, program(n, smart, seed), s)) == R.game(R.ticks(n, w, h, k, smart, R.Run{s, seed})) : S.Game}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      ticks_play(p, w, h, k, smart, P.step(w, h, k, R.turn(smart, seed, s), s), R.next(seed))

def Laws.the_game_wins(a, b, k, smart, seed, n, enough, c):
  +pick = R.draw(seed, B.zigzag(1n+a, 1n+b))
  %ticks_play(n, B.width(a), B.height(b), k, smart, B.start(a, b, k, pick), R.next(seed)) : S.T(S.won_over(B.width(a), B.height(b), c, _))
  Laws.always_wins(a, b, k, pick, n, enough, program(n, smart, R.next(seed)), c)
