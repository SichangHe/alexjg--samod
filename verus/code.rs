// =====================================================================================
// The samod code on top of the verified copy of the Automerge code, and the theorems about it.
//
// This file is a module of a crate made by join.sh. The crate also has
//   - the proof about the real Automerge code (crates `model`, `hash`, ..., `conform`: folder verus/ of the Automerge fork);
//   - `samod`: the session model and its theorems (model_base.rs and part11.rs to part19.rs of this folder).
// So nothing is assumed here about generate_sync_message and receive_sync_message: they are the functions of `conform`, with the
// contracts proved there. The conditions of these contracts are written out below as conditions of samod's functions.
//
// Copy of samod-core/src/actors/document/peer_doc_connection.rs and of State::{new, new_read_only, set_read_only} (Automerge,
// sync/state.rs) with labelled changes. diff_orig.py prints the difference to the originals.
// =====================================================================================
use vstd::prelude::*;
use std::collections::BTreeSet;
use crate::model as M;
use crate::hash::*;
use crate::conform::*;
use crate::builder::*;
use crate::samod as S;
use crate::samod::{SStep, FW};
use crate::samod::own_timers as T;
use crate::samod::plain_live as L;

verus! {
broadcast use {group_hash, group_hlt, lemma_obeys_cmp, group_wf};

// =====================================================================================
// 1. The two contracts of Automerge give what the samod session model says about a call.
// =====================================================================================
pub open spec fn omsg(r: Option<Message>) -> Option<M::Msg> { match r { Some(m) => Some(abs_msg(m)), None => None } }
// the call was made by a side that may write, to a peer that may write
pub open spec fn st_ok(s: State, a: Automerge) -> bool { st_wf(s, a) && !s.read_only && !s.peer_read_only }
// limits of the real code that nothing checks at run time (conform.rs)
pub open spec fn gen_fits(a: Automerge) -> bool { a_small(a) && a_readable(a) }

pub open spec fn gen_conf(p0: M::Peer, p1: M::Peer, r: Option<M::Msg>) -> bool {
    exists|bloom: ISet<int>, fake: bool| p0.doc.difference(M::closure(gdeps(), N(), p0.shared_heads)).subset_of(bloom)
        && (p1, r) == #[trigger] S::gen(gdeps(), N(), p0, bloom, fake)
}
pub proof fn lemma_gen_join(a: Automerge, s0: State, s1: State, r: Option<Message>)
    requires a_wf(a), gen_post(a, s0, s1, r), out_acc(r),
    ensures gen_conf(abs_peer(a, s0), abs_peer(a, s1), omsg(r)),
        match r { Some(m) => msg_acc(m, a) && chunk_set(m.changes).subset_of(a_doc(a).union(a_queue(a))), None => true },
{
    let d = gdeps(); let n = N(); let p = abs_peer(a, s0); let fake = fake_of(s0);
    let (bloom, send, pay) = choose|bloom: ISet<int>, send: ISet<int>, pay: ISet<int>| {
        &&& a_doc(a).difference(M::closure(a_deps(a), a_n(a), vset(s0.shared_heads@))).subset_of(bloom)
        &&& send_ok(a, p, send, pay)
        &&& abs_peer(a, s1) == (#[trigger] M::gen_s(a_deps(a), a_n(a), p, bloom, fake, send, pay)).0
        &&& gen_msg_ok(p, r, M::gen_s(a_deps(a), a_n(a), p, bloom, fake, send, pay).1) };
    let g = M::gen_s(d, n, p, bloom, fake, send, pay);
    let ord = send == M::send_set(d, n, p) && pay == send;
    // samod's model marks "whole document" by the number -1 in `bloom`
    let clean = bloom.remove(-1);
    let b2 = if ord { clean } else { clean.insert(-1) };
    assert(S::unmark(b2) =~= clean) by { reveal(S::unmark); }
    assert(p.doc.difference(M::closure(d, n, p.shared_heads)).subset_of(b2));
    assert(S::whole(d, n, p, b2) == !ord) by { reveal(S::whole); }
    assert(S::reset_msg(M::heads(d, p.doc)) == M::reset_msg(M::heads(d, p.doc))) by { reveal(S::reset_msg); reveal(M::reset_msg); }
    // the filter in a real message holds hashes only, so never the number -1
    let h = S::gen(d, n, p, b2, fake);
    assert(h.0 == g.0);
    assert(h.1 == omsg(r)) by {
        if let Some(m) = r {
            assert(g.1 == Some(abs_msg(m)));
            if !M::must_reset(p) && abs_msg(m).have.len() > 0 {
                assert(abs_msg(m).have[0] == abs_have(m.have@[0]));
                assert(abs_msg(m).have[0].bloom == bloom);
                assert(!bloom.contains(-1));
                assert(clean =~= bloom);
            }
        }
    }
    // the message is one that receive_sync_message is proved for
    if let Some(m) = r {
        assert(pay.subset_of(M::doc_pay(p))) by {
            if ord { lemma_hts_subset(d, n, a_doc(a), if p.their_have is Some { p.their_have->Some_0 } else { Seq::empty() }, if p.their_need is Some { p.their_need->Some_0 } else { ISet::empty() }); }
        }
        M::lemma_gens_props(d, n, p, bloom, fake, send, pay);
        assert(chunk_set(m.changes).subset_of(M::doc_pay(p)));
        assert(chained(chunk_set(m.changes))) by { reveal(chained); }
        assert(abs_msg(m).have.len() == m.have@.len());
    }
}
pub open spec fn mismatch(r: Result<(), AutomergeError>) -> bool { r is Err && r->Err_0 is PatchLogMismatch }
pub proof fn lemma_recv_join(a0: Automerge, s0: State, msg: Message, a1: Automerge, s1: State, r: Result<(), AutomergeError>)
    requires recv_post(a0, s0, msg, a1, s1, r), !mismatch(r),
    ensures S::recv_conf(gdeps(), N(), abs_peer(a0, s0), abs_msg(msg), abs_peer(a1, s1), r is Ok),
        a_wf(a1), st_ok(s0, a0) ==> st_ok(s1, a1),
{
    let p = abs_peer(a0, s0); let m = abs_msg(msg); let s2 = a_doc(a1);
    if r is Ok {
        assert(seen(p, msg).queue == p.queue && seen(p, msg).doc == p.doc);
        if msg_sr(msg) { assert(M::recv(gdeps(), N(), seen(p, msg), m, s2) =~= M::recv(gdeps(), N(), M::tmo(p), m, s2)); }
    } else {
        let p1 = abs_peer(a1, s1);
        if msg_sr(msg) { assert(p1 =~= M::Peer { in_flight: false, sent_hashes: ISet::empty(), queue: p1.queue, ..p }); }
        else { assert(p1 =~= M::Peer { in_flight: false, queue: p1.queue, ..p }); }
    }
}

// =====================================================================================
// 2. The copied code
// =====================================================================================
// a sync state as State::new() makes it (nr: with needs_reset set)
pub open spec fn is_fresh(s: State, nr: bool) -> bool { abs_state(s) == S::fresh(abs_state(s), nr) && !s.peer_read_only }
pub proof fn lemma_is_fresh(s: State, nr: bool, a: Automerge, s0: State)
    requires is_fresh(s, nr), ensures st_wf(s, a), abs_peer(a, s) == S::fresh(abs_peer(a, s0), nr),
{
    assert(s.last_sent_heads@.len() == 0) by { if s.last_sent_heads@.len() > 0 { assert(vset(s.last_sent_heads@).contains(rank(s.last_sent_heads@[0]))); } }
    assert(s.their_heads is None && s.their_have is None);
    assert(vset(s.shared_heads@) == ISet::<int>::empty());
    assert(abs_peer(a, s) =~= S::fresh(abs_peer(a, s0), nr));
}
impl State {
    // CHANGE [S1]: Default::default() is written out (derived Default).
    pub fn new() -> (r: State) ensures is_fresh(r, false), !r.read_only, r.their_capabilities is None,
    {
        let r = State {
            shared_heads: Vec::new(), last_sent_heads: Vec::new(), their_heads: None, their_need: None, their_have: None,
            sent_hashes: BTreeSet::new(), in_flight: false, have_responded: false, their_capabilities: None,
            read_only: false, peer_read_only: false, needs_reset: false,
        };
        proof {
            assert(vset(r.shared_heads@) =~= ISet::<int>::empty()); assert(vset(r.last_sent_heads@) =~= ISet::<int>::empty());
            assert(bset(r.sent_hashes) =~= ISet::<int>::empty());
            assert(abs_state(r) =~= S::fresh(abs_state(r), false));
        }
        r
    }
    // CHANGE [S1].
    pub fn new_read_only() -> (r: State) ensures is_fresh(r, false), r.read_only,
    {
        let r = State {
            read_only: true,
            ..State::new()
        };
        proof { assert(abs_state(r) =~= S::fresh(abs_state(r), false)); }
        r
    }
    pub fn set_read_only(&mut self, read_only: bool)
        ensures final(self).read_only == read_only,
            old(self).read_only == read_only ==> *final(self) == *old(self),
            old(self).read_only && !read_only ==> is_fresh(*final(self), true),
            !old(self).read_only && read_only ==> *final(self) == (State { read_only: true, in_flight: false, have_responded: false, ..*old(self) }),
    {
        if self.read_only == read_only {
            return;
        }
        if self.read_only && !read_only {
            let their_capabilities = self.their_capabilities.take();
            // CHANGE [S1].
            *self = State {
                their_capabilities,
                read_only: false,
                needs_reset: true,
                ..State::new()
            };
            proof {
                assert(vset(self.shared_heads@) == ISet::<int>::empty());
                assert(abs_state(*self) =~= S::fresh(abs_state(*self), true));
            }
        } else {
            self.read_only = true;
            self.in_flight = false;
            self.have_responded = false;
        }
    }
}

// CHANGE [S2]: PeerDocConnection is reduced to its sync state and two answers it needs: `can_write` stands for self.can_write() (a
// lookup of the share policy), `exchanged` for state.last_sent.is_some() || state.last_received.is_some(). The bookkeeping for the user
// interface (self.state, self.dirty) and the measurement of time are left out; they never change sync_state.
pub struct PDC { pub sync_state: State, pub can_write: bool, pub exchanged: bool }

// ---- what one batch of generate_sync_messages does: `k` calls and corrections, one after the other
pub open spec fn gen_call(a: Automerge, s0: State, s1: State, r: Option<Message>) -> bool {
    gen_fits(a) && gen_post(a, s0, s1, r) && out_acc(r) && ((!s0.needs_reset || !st_sr(s0)) ==> out_wf(r))
}
// samod's correction of last_sent_heads
pub open spec fn patch_call(s0: State, s1: State) -> bool { s1 == (State { last_sent_heads: s1.last_sent_heads, ..s0 }) && sorted_strict(s1.last_sent_heads@) }
pub open spec fn one_call(a: Automerge, s: State, ms0: Seq<Message>, r: Option<Message>, s1: State, ms: Seq<Message>) -> bool {
    (gen_call(a, s, s1, r) && ms == (match r { Some(m) => ms0.push(m), None => ms0 })) || (r is None && patch_call(s, s1) && ms == ms0)
}
pub open spec fn batch(a: Automerge, s0: State, s1: State, ms: Seq<Message>, k: nat) -> bool decreases k {
    if k == 0 { s1 == s0 && ms == Seq::<Message>::empty() } else {
        exists|s: State, ms0: Seq<Message>, r: Option<Message>| batch(a, s0, s, ms0, (k - 1) as nat) && #[trigger] one_call(a, s, ms0, r, s1, ms)
    }
}
// `batch` alone would also allow a program that never sends (k = 0) or stops too early. So generate_sync_messages must also show the list
// `t` of ALL its calls: at least one; it goes on exactly after a message that does not state the real newest changes (`more`), and then
// first corrects last_sent_heads to what that message said; and it returns every message that it got.
pub struct Call { pub s0: State, pub s1: State, pub r: Option<Message> }
pub open spec fn more(a: Automerge, r: Option<Message>) -> bool { match r { Some(m) => vset(m.heads@) != M::heads(gdeps(), a_doc(a)), None => false } }
pub open spec fn corrected(s1: State, r: Option<Message>, s2: State) -> bool { patch_call(s1, s2) && match r { Some(m) => s2.last_sent_heads@ == m.heads@, None => false } }
pub open spec fn call_at(a: Automerge, t: Seq<Call>, i: int) -> bool {
    gen_call(a, t[i].s0, t[i].s1, t[i].r) && did_gen(a, t[i].s0, t[i].s1, t[i].r) && (i > 0 ==> more(a, t[i - 1].r) && corrected(t[i - 1].s1, t[i - 1].r, t[i].s0))
}
pub open spec fn results(t: Seq<Call>) -> Seq<Message> decreases t.len() {
    if t.len() == 0 { Seq::empty() } else { match t.last().r { Some(m) => results(t.drop_last()).push(m), None => results(t.drop_last()) } }
}
pub open spec fn calls(a: Automerge, s0: State, s1: State, ms: Seq<Message>, t: Seq<Call>) -> bool {
    t.len() > 0 && t[0].s0 == s0 && t.last().s1 == s1 && !more(a, t.last().r) && ms == results(t) && forall|i: int| 0 <= i < t.len() ==> #[trigger] call_at(a, t, i)
}
// a second round of the loop is only needed after the fallback reset, which clears needs_reset
proof fn lemma_followup(a: Automerge, s0: State, s1: State, m: Message, heads: Seq<ChangeHash>)
    requires gen_call(a, s0, s1, Some(m)), a_wf(a), m.heads@ != heads, sorted_strict(heads), vset(heads) == M::heads(gdeps(), a_doc(a)),
    ensures s0.needs_reset, !s1.needs_reset, more(a, Some(m)),
{
    lemma_gen_join(a, s0, s1, Some(m));
    let p = abs_peer(a, s0);
    if vset(m.heads@) == vset(heads) { lemma_sorted_eq(m.heads@, heads); }
    let (bloom, fake) = choose|bloom: ISet<int>, fake: bool| (abs_peer(a, s1), Some(abs_msg(m))) == #[trigger] S::gen(gdeps(), N(), p, bloom, fake);
    reveal(S::reset_msg);
    assert(abs_msg(m).heads == vset(m.heads@));
}

impl PDC {
    // original: peer_doc_connection.rs reset_sync_state
    pub fn reset_sync_state(&mut self)
        ensures is_fresh(final(self).sync_state, false), final(self).sync_state.read_only == !old(self).can_write, final(self).can_write == old(self).can_write,
    {
        self.sync_state = if self.can_write {
            State::new()
        } else {
            State::new_read_only()
        };
    }
    // original: prepare_request
    pub fn prepare_request(&mut self)
        ensures old(self).exchanged ==> is_fresh(final(self).sync_state, true) && !final(self).sync_state.read_only,
            !old(self).exchanged ==> final(self).sync_state == old(self).sync_state,
    {
        if self.exchanged {
            self.sync_state.set_read_only(true);
            self.sync_state.set_read_only(false);
        }
    }
    // original: on_sync_timeout
    pub fn on_sync_timeout(&mut self)
        ensures timeout_call(old(self).sync_state, final(self).sync_state),
    {
        self.sync_state.on_timeout();
    }
    // original: receive_sync_message. CHANGE [S3]: `?` -> the result itself; no measurement of time.
    pub fn receive_sync_message(&mut self, doc: &mut Automerge, msg: Message) -> (r: Result<(), AutomergeError>)
        requires a_wf(*old(doc)), st_ok(old(self).sync_state, *old(doc)), msg_acc(msg, *old(doc)), a_fits(*old(doc), msg),
        ensures recv_post(*old(doc), old(self).sync_state, msg, *final(doc), final(self).sync_state, r),
            did_recv(*old(doc), old(self).sync_state, msg, *final(doc), final(self).sync_state, r),
            !mismatch(r), a_wf(*final(doc)) && st_ok(final(self).sync_state, *final(doc)),
            // a message is refused only for one of the named reasons (conform.rs, may_refuse)
            r is Err ==> may_refuse(*old(doc), chunk_set(msg.changes)),
    {
        let r = doc.receive_sync_message(&mut self.sync_state, msg);
        proof { lemma_recv_join(*old(doc), old(self).sync_state, msg, *doc, self.sync_state, r); }
        r
    }
    // original: generate_sync_messages. CHANGE [S4]: messages without the time each took; `!=` on Vec -> !vec_eq; clone_from -> `= clone()`;
    // `let ... else` -> match.
    pub fn generate_sync_messages(&mut self, doc: &Automerge) -> (messages: Vec<Message>)
        requires a_wf(*doc), gen_fits(*doc), st_ok(old(self).sync_state, *doc),
        ensures st_ok(final(self).sync_state, *doc), exists|k: nat| batch(*doc, old(self).sync_state, final(self).sync_state, messages@, k),
            exists|t: Seq<Call>| #[trigger] calls(*doc, old(self).sync_state, final(self).sync_state, messages@, t),
    {
        let heads = doc.get_heads();
        let mut messages: Vec<Message> = Vec::new();
        let ghost s0 = self.sync_state;
        let ghost mut k: nat = 0;
        let ghost mut t: Seq<Call> = Seq::empty();
        assert(messages@ =~= Seq::<Message>::empty());
        loop
            invariant_except_break t.len() == 0 ==> self.sync_state == s0,
                t.len() > 0 ==> more(*doc, t.last().r) && corrected(t.last().s1, t.last().r, self.sync_state),
            invariant a_wf(*doc), gen_fits(*doc), st_ok(self.sync_state, *doc), batch(*doc, s0, self.sync_state, messages@, k),
                sorted_strict(heads@), vset(heads@) == M::heads(gdeps(), a_doc(*doc)),
                messages@ == results(t), forall|i: int| 0 <= i < t.len() ==> #[trigger] call_at(*doc, t, i),
                t.len() > 0 ==> t[0].s0 == s0,
            ensures st_ok(self.sync_state, *doc), batch(*doc, s0, self.sync_state, messages@, k), calls(*doc, s0, self.sync_state, messages@, t),
            decreases (if self.sync_state.needs_reset { 1nat } else { 0nat }),
        {
            let ghost before = self.sync_state; let ghost ms0 = messages@;
            let r = doc.generate_sync_message(&mut self.sync_state);
            let ghost mid = self.sync_state;
            assert(gen_call(*doc, before, mid, r));
            proof {
                lemma_gen_join(*doc, before, mid, r);
                let t0 = t; let c = Call { s0: before, s1: mid, r };
                t = t0.push(c);
                assert(t.drop_last() =~= t0);
                assert forall|i: int| 0 <= i < t.len() implies #[trigger] call_at(*doc, t, i) by { if i < t0.len() { assert(call_at(*doc, t0, i)); } }
            }
            let msg = match r { Some(m) => m, None => {
                proof { lemma_batch_one(*doc, s0, before, ms0, r, mid, ms0, k); k = k + 1; }
                break;
            } };
            let follow_up = !vec_eq(&msg.heads, &heads);
            if follow_up {
                self.sync_state.last_sent_heads = msg.heads.clone();
            }
            proof {
                lemma_batch_one(*doc, s0, before, ms0, r, mid, ms0.push(msg), k);
                k = k + 1;
                if follow_up {
                    lemma_followup(*doc, before, mid, msg, heads@);
                    let none: Option<Message> = None;
                    assert(patch_call(mid, self.sync_state));
                    lemma_batch_one(*doc, s0, mid, ms0.push(msg), none, self.sync_state, ms0.push(msg), k);
                    k = k + 1;
                }
            }
            messages.push(msg);
            if !follow_up {
                break;
            }
        }
        messages
    }
    // original: document_actor.rs, input SyncTimeout, for one connection: on_sync_timeout, then step() calls generate_sync_messages
    // (between them the original calls repeat_unanswered_read_only, which does nothing unless this side is read-only)
    pub fn timeout_tick(&mut self, doc: &Automerge) -> (messages: Vec<Message>)
        requires a_wf(*doc), gen_fits(*doc), st_ok(old(self).sync_state, *doc),
        ensures st_ok(final(self).sync_state, *doc),
            exists|s: State, k: nat, t: Seq<Call>| timeout_call(old(self).sync_state, s) && #[trigger] batch(*doc, s, final(self).sync_state, messages@, k)
                && #[trigger] calls(*doc, s, final(self).sync_state, messages@, t),
    {
        self.on_sync_timeout();
        self.generate_sync_messages(doc)
    }
}
proof fn lemma_batch_one(a: Automerge, s0: State, s: State, ms0: Seq<Message>, r: Option<Message>, s1: State, ms: Seq<Message>, k: nat)
    requires batch(a, s0, s, ms0, k), one_call(a, s, ms0, r, s1, ms), ensures batch(a, s0, s1, ms, k + 1),
{ assert(((k + 1) - 1) as nat == k); }
pub open spec fn timeout_call(s0: State, s1: State) -> bool {
    abs_state(s1) == M::tmo(abs_state(s0)) && s1.their_capabilities == s0.their_capabilities && s1.read_only == s0.read_only && s1.peer_read_only == s0.peer_read_only
    && forall|a: Automerge| st_wf(s1, a) == st_wf(s0, a)
}

// =====================================================================================
// 3. A session between two computers that run this code, and what it does in the session model
// =====================================================================================
// two documents, two sync states, and the messages on their way (q[i]: sent by side i, oldest first)
pub struct Conf { pub a: Seq<Automerge>, pub s: Seq<State>, pub q: Seq<Seq<Message>> }
pub open spec fn abs_q(q: Seq<Message>) -> Seq<M::Msg> { Seq::new(q.len(), |j: int| abs_msg(q[j])) }
pub open spec fn abs_fw(c: Conf) -> FW { FW { peers: seq![abs_peer(c.a[0], c.s[0]), abs_peer(c.a[1], c.s[1])], q: seq![abs_q(c.q[0]), abs_q(c.q[1])] } }
pub open spec fn side_ok(c: Conf, i: int) -> bool {
    a_wf(c.a[i]) && st_ok(c.s[i], c.a[i]) && forall|j: int| 0 <= j < c.q[i].len() ==> msg_acc(#[trigger] c.q[i][j], c.a[i])
}
pub open spec fn conf_ok(c: Conf) -> bool { c.a.len() == 2 && c.s.len() == 2 && c.q.len() == 2 && side_ok(c, 0) && side_ok(c, 1) }

pub enum CStep {
    Gen { who: int },               // a call of generate_sync_message; a message goes to the end of the queue
    Patch { who: int },             // samod's correction of last_sent_heads in generate_sync_messages
    Recv { who: int, ok: bool },    // a call of receive_sync_message with the oldest message; ok: it returned Ok
    Drop { who: int },              // the oldest message is lost, or samod throws it away
    Timeout { who: int },           // on_sync_timeout
    Fresh { who: int, nr: bool },   // reset_sync_state (nr = false) or prepare_request (nr = true)
    Reconnect,                      // a new connection: two new sync states, nothing on its way
    Edit { who: int },              // the user changes the document. ASSUMED: this adds one new change (no code is verified for it)
}
pub open spec fn pop(q: Seq<Seq<Message>>, i: int) -> Seq<Seq<Message>> { q.update(i, q[i].subrange(1, q[i].len() as int)) }
pub open spec fn side(who: int) -> bool { who == 0 || who == 1 }
pub open spec fn gen_step(c: Conf, who: int, s1: State, r: Option<Message>, c2: Conf) -> bool {
    gen_call(c.a[who], c.s[who], s1, r)
    && c2 == (Conf { a: c.a, s: c.s.update(who, s1), q: match r { Some(m) => c.q.update(who, c.q[who].push(m)), None => c.q } })
}
pub open spec fn recv_step(c: Conf, who: int, a1: Automerge, s1: State, r: Result<(), AutomergeError>, c2: Conf) -> bool {
    c.q[1 - who].len() > 0 && a_fits(c.a[who], c.q[1 - who][0])
    && recv_post(c.a[who], c.s[who], c.q[1 - who][0], a1, s1, r) && !mismatch(r)
    && (r is Err ==> may_refuse(c.a[who], chunk_set(c.q[1 - who][0].changes)))
    && c2 == (Conf { a: c.a.update(who, a1), s: c.s.update(who, s1), q: pop(c.q, 1 - who) })
}
pub open spec fn edit_step(c: Conf, who: int, a1: Automerge, ch: int, c2: Conf) -> bool {
    S::sguard(gdeps(), N(), abs_fw(c), SStep::Edit { who, c: ch }) && a_wf(a1) && a_doc(a1) == a_doc(c.a[who]).insert(ch) && a_queue(a1) == a_queue(c.a[who])
    && c2 == (Conf { a: c.a.update(who, a1), s: c.s, q: c.q })
}
pub open spec fn cstep(c: Conf, st: CStep, c2: Conf) -> bool {
    match st {
        CStep::Gen { who } => side(who) && exists|s1: State, r: Option<Message>| gen_step(c, who, s1, r, c2),
        CStep::Patch { who } => side(who) && patch_call(c.s[who], c2.s[who]) && c2 == (Conf { a: c.a, s: c.s.update(who, c2.s[who]), q: c.q }),
        CStep::Recv { who, ok } => side(who) && exists|a1: Automerge, s1: State, r: Result<(), AutomergeError>| (r is Ok) == ok && #[trigger] recv_step(c, who, a1, s1, r, c2),
        CStep::Drop { who } => side(who) && c.q[1 - who].len() > 0 && c2 == (Conf { a: c.a, s: c.s, q: pop(c.q, 1 - who) }),
        CStep::Timeout { who } => side(who) && timeout_call(c.s[who], c2.s[who]) && c2 == (Conf { a: c.a, s: c.s.update(who, c2.s[who]), q: c.q }),
        CStep::Fresh { who, nr } => side(who) && is_fresh(c2.s[who], nr) && !c2.s[who].read_only && c2 == (Conf { a: c.a, s: c.s.update(who, c2.s[who]), q: c.q }),
        CStep::Reconnect => c2.s.len() == 2 && is_fresh(c2.s[0], false) && is_fresh(c2.s[1], false) && !c2.s[0].read_only && !c2.s[1].read_only
            && c2.a == c.a && c2.q == seq![Seq::<Message>::empty(), Seq::<Message>::empty()],
        CStep::Edit { who } => side(who) && exists|a1: Automerge, ch: int| #[trigger] edit_step(c, who, a1, ch, c2),
    }
}
// Each step of the code is one or two steps of the session model. Always two are given: `nop` fills up.
pub open spec fn nop(fw: FW, who: int) -> SStep { SStep::Patch { who, h: fw.peers[who].last_sent_heads } }
pub open spec fn two(f: FW, x: SStep, y: SStep, f2: FW) -> bool {
    let d = gdeps(); let n = N();
    S::snext(d, n, f, x, S::sapply(d, n, f, x)) && S::snext(d, n, S::sapply(d, n, f, x), y, f2)
}
// a step that the liveness theorem allows: no edit, no restart, and no waiting change is lost (a failing receive could do this)
pub open spec fn live_step(c: Conf, st: CStep, c2: Conf) -> bool {
    match st {
        CStep::Edit { .. } | CStep::Fresh { .. } | CStep::Reconnect => false,
        CStep::Recv { who, ok } => ok || a_queue(c2.a[who]) == a_queue(c.a[who]),
        _ => true,
    }
}
// So the model run has a generate, a receive or a loss exactly where the code run has one.
pub open spec fn shape(st: CStep, x: SStep, y: SStep) -> bool {
    match st {
        CStep::Timeout { who } => x is Patch && y == (SStep::Timeout { who }),
        CStep::Gen { who } => T::gen_by(x, who) && y is Patch,
        CStep::Recv { who, ok } => (x is Patch || x is Timeout || x is Forget) && if ok { T::recv_by(y, who) } else { T::drop_by(y, who) },
        CStep::Drop { who } => x is Patch && T::drop_by(y, who),
        CStep::Patch { .. } => x is Patch && y is Patch,
        CStep::Fresh { .. } => x is Patch && y is Fresh,
        CStep::Reconnect => x is Patch && y is Reconnect,
        CStep::Edit { .. } => x is Patch && y is Edit,
    }
}
pub open spec fn sim(c: Conf, st: CStep, c2: Conf, x: SStep, y: SStep) -> bool {
    two(abs_fw(c), x, y, abs_fw(c2)) && shape(st, x, y) && (live_step(c, st, c2) ==> T::allowed(x) && T::allowed(y))
}
proof fn lemma_nop(c: Conf, who: int)
    requires side(who), c.a.len() == 2, c.s.len() == 2, c.q.len() == 2,
    ensures ({ let f = abs_fw(c); S::snext(gdeps(), N(), f, nop(f, who), f) && S::sapply(gdeps(), N(), f, nop(f, who)) == f }),
{
    let f = abs_fw(c); let g = S::sapply(gdeps(), N(), f, nop(f, who));
    assert(g.peers =~= f.peers);
}
proof fn lemma_abs_side(c: Conf, who: int, a1: Automerge, s1: State)
    requires side(who), c.a.len() == 2, c.s.len() == 2,
    ensures abs_fw(Conf { a: c.a.update(who, a1), s: c.s.update(who, s1), q: c.q }) == (FW { peers: abs_fw(c).peers.update(who, abs_peer(a1, s1)), q: abs_fw(c).q }),
{
    let c2 = Conf { a: c.a.update(who, a1), s: c.s.update(who, s1), q: c.q };
    assert(abs_fw(c2).peers =~= abs_fw(c).peers.update(who, abs_peer(a1, s1)));
}
proof fn lemma_abs_push(q: Seq<Message>, m: Message) ensures abs_q(q.push(m)) == abs_q(q).push(abs_msg(m)) { assert(abs_q(q.push(m)) =~= abs_q(q).push(abs_msg(m))); }
proof fn lemma_abs_pop(q: Seq<Message>) requires q.len() > 0, ensures abs_q(q.subrange(1, q.len() as int)) == abs_q(q).subrange(1, q.len() as int), abs_q(q).len() == q.len(), abs_q(q)[0] == abs_msg(q[0])
{ assert(abs_q(q.subrange(1, q.len() as int)) =~= abs_q(q).subrange(1, q.len() as int)); }

proof fn lemma_cstep_gen(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Gen,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Gen_who;
    let (s1, r) = choose|s1: State, r: Option<Message>| gen_step(c, who, s1, r, c2);
    let a = c.a[who]; let p = abs_peer(a, c.s[who]);
    lemma_gen_join(a, c.s[who], s1, r);
    let (bloom, fake) = choose|bloom: ISet<int>, fake: bool| p.doc.difference(M::closure(d, n, p.shared_heads)).subset_of(bloom)
        && (abs_peer(a, s1), omsg(r)) == #[trigger] S::gen(d, n, p, bloom, fake);
    let x = SStep::Gen { who, bloom, fake };
    assert(f.peers[who] == p);
    lemma_abs_side(c, who, a, s1);
    assert(c.a.update(who, a) =~= c.a);
    if let Some(m) = r { lemma_abs_push(c.q[who], m); }
    assert(S::sapply(d, n, f, x).q =~= f2.q);
    assert(S::sapply(d, n, f, x) == f2);
    assert(S::snext(d, n, f, x, f2));
    lemma_nop(c2, who);
    assert(sim(c, st, c2, x, nop(f2, who)));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_patch(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Patch,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Patch_who;
    let s1 = c2.s[who]; let a = c.a[who];
    let y = SStep::Patch { who, h: vset(s1.last_sent_heads@) };
    lemma_abs_side(c, who, a, s1); assert(c.a.update(who, a) =~= c.a);
    assert(abs_peer(a, s1) =~= M::Peer { last_sent_heads: vset(s1.last_sent_heads@), ..f.peers[who] });
    assert(S::sapply(d, n, f, y) == f2);
    assert(sim(c, st, c2, nop(f, who), y));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_recv(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Recv,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Recv_who;
    let ok = st->Recv_ok;
    let (a1, s1, r) = choose|a1: Automerge, s1: State, r: Result<(), AutomergeError>| (r is Ok) == ok && #[trigger] recv_step(c, who, a1, s1, r, c2);
    let y0 = 1 - who; let msg = c.q[y0][0]; let m = abs_msg(msg);
    let p = f.peers[who]; let p1 = abs_peer(a1, s1);
    lemma_recv_join(c.a[who], c.s[who], msg, a1, s1, r);
    lemma_abs_side(c, who, a1, s1); lemma_abs_pop(c.q[y0]);
    assert(f2.peers == f.peers.update(who, p1));
    assert(f2.q =~= f.q.update(y0, f.q[y0].subrange(1, f.q[y0].len() as int)));
    if ok {
        let y = SStep::Recv { who, s2: p1.doc };
        let x = if p1 == M::recv(d, n, p, m, p1.doc) { nop(f, who) } else { SStep::Timeout { who } };
        let g = S::sapply(d, n, f, x);
        assert(g.q == f.q);
        assert(S::abs_w(g).net[y0].contains(m)) by { assert(g.q[y0].contains(m)); }
        assert(S::sapply(d, n, g, y).peers =~= f2.peers);
        assert(S::sapply(d, n, g, y) == f2);
        assert(sim(c, st, c2, x, y));
    } else {
        let clear = !(p1 == M::Peer { in_flight: false, queue: p1.queue, ..p });
        let y = SStep::DropRecv { who, touch: true, clear };
        let x = if p1.queue == p.queue { nop(f, who) } else { SStep::Forget { who, kept: p1.queue } };
        let g = S::sapply(d, n, f, x);
        assert(S::sapply(d, n, g, y).peers =~= f2.peers);
        assert(S::sapply(d, n, g, y) == f2);
        assert(sim(c, st, c2, x, y));
    }
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_drop(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Drop,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Drop_who;
    let y = SStep::DropRecv { who, touch: false, clear: false };
    lemma_abs_pop(c.q[1 - who]);
    assert(S::sapply(d, n, f, y).q =~= f2.q);
    assert(sim(c, st, c2, nop(f, who), y));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_timeout(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Timeout,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Timeout_who;
    let s1 = c2.s[who]; let a = c.a[who]; let y = SStep::Timeout { who };
    lemma_abs_side(c, who, a, s1); assert(c.a.update(who, a) =~= c.a);
    assert(abs_peer(a, s1) =~= M::tmo(f.peers[who]));
    assert(S::sapply(d, n, f, y) == f2);
    assert(sim(c, st, c2, nop(f, who), y));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_fresh(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Fresh,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Fresh_who;
    let nr = st->Fresh_nr;
    let s1 = c2.s[who]; let a = c.a[who]; let y = SStep::Fresh { who, nr };
    lemma_is_fresh(s1, nr, a, c.s[who]);
    lemma_abs_side(c, who, a, s1); assert(c.a.update(who, a) =~= c.a);
    assert(S::sapply(d, n, f, y) == f2);
    assert(sim(c, st, c2, nop(f, who), y));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_reconnect(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Reconnect,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let y = SStep::Reconnect;
    lemma_is_fresh(c2.s[0], false, c.a[0], c.s[0]); lemma_is_fresh(c2.s[1], false, c.a[1], c.s[1]);
    assert(abs_q(Seq::<Message>::empty()) =~= Seq::<M::Msg>::empty());
    assert(S::sapply(d, n, f, y).peers =~= f2.peers); assert(S::sapply(d, n, f, y).q =~= f2.q);
    assert(sim(c, st, c2, nop(f, 0), y));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
proof fn lemma_cstep_edit(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2), st is Edit,
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_nop(c, 0); lemma_nop(c, 1);
    let who = st->Edit_who;
    let (a1, ch) = choose|a1: Automerge, ch: int| #[trigger] edit_step(c, who, a1, ch, c2);
    let y = SStep::Edit { who, c: ch };
    lemma_abs_side(c, who, a1, c.s[who]); assert(c.s.update(who, c.s[who]) =~= c.s);
    assert(abs_peer(a1, c.s[who]) =~= M::Peer { doc: f.peers[who].doc.insert(ch), ..f.peers[who] });
    assert(S::sapply(d, n, f, y) == f2);
    assert(sim(c, st, c2, nop(f, who), y));
    assert(side_ok(c2, 0) && side_ok(c2, 1));
}
// THE LINK. A step of the code is a step (or two) of the session model that the samod theorems are about, and it keeps the conditions
// under which the Automerge functions are proved.
pub proof fn lemma_cstep(c: Conf, st: CStep, c2: Conf)
    requires conf_ok(c), cstep(c, st, c2),
    ensures conf_ok(c2), exists|x: SStep, y: SStep| sim(c, st, c2, x, y),
{
    match st {
        CStep::Gen { .. } => lemma_cstep_gen(c, st, c2),
        CStep::Patch { .. } => lemma_cstep_patch(c, st, c2),
        CStep::Recv { .. } => lemma_cstep_recv(c, st, c2),
        CStep::Drop { .. } => lemma_cstep_drop(c, st, c2),
        CStep::Timeout { .. } => lemma_cstep_timeout(c, st, c2),
        CStep::Fresh { .. } => lemma_cstep_fresh(c, st, c2),
        CStep::Reconnect => lemma_cstep_reconnect(c, st, c2),
        CStep::Edit { .. } => lemma_cstep_edit(c, st, c2),
    }
}

// =====================================================================================
// 4. The theorems about the code
// =====================================================================================
// the start of a connection: two new sync states, nothing on its way, no change waits for another one
pub open spec fn c_init(c: Conf) -> bool {
    c.a.len() == 2 && c.s.len() == 2 && c.q == seq![Seq::<Message>::empty(), Seq::<Message>::empty()]
    && forall|i: int| 0 <= i < 2 ==> a_wf(#[trigger] c.a[i]) && a_queue(c.a[i]) == ISet::<int>::empty() && is_fresh(c.s[i], false) && !c.s[i].read_only
}
// c is reached from the start of a connection in k steps of any kind
pub open spec fn creach(c: Conf, k: nat) -> bool decreases k {
    if k == 0 { c_init(c) } else { exists|c0: Conf, st: CStep| creach(c0, (k - 1) as nat) && #[trigger] cstep(c0, st, c) }
}
pub proof fn lemma_creach(c: Conf, k: nat)
    requires creach(c, k), ensures conf_ok(c), S::sreach(gdeps(), N(), abs_fw(c), 2 * k), M::wf(gdeps(), N()),
    decreases k,
{
    let d = gdeps(); let n = N();
    if k == 0 {
        lemma_is_fresh(c.s[0], false, c.a[0], c.s[0]); lemma_is_fresh(c.s[1], false, c.a[1], c.s[1]);
        assert(a_wf(c.a[0]) && a_wf(c.a[1]));
        assert(abs_q(Seq::<Message>::empty()) =~= Seq::<M::Msg>::empty());
        assert(side_ok(c, 0) && side_ok(c, 1));
        assert(S::s_init(abs_fw(c), d, n));
    } else {
        let (c0, st) = choose|c0: Conf, st: CStep| creach(c0, (k - 1) as nat) && #[trigger] cstep(c0, st, c);
        lemma_creach(c0, (k - 1) as nat); lemma_cstep(c0, st, c);
        let (x, y) = choose|x: SStep, y: SStep| sim(c0, st, c, x, y);
        let f0 = abs_fw(c0); let g = S::sapply(d, n, f0, x); let j = (2 * (k - 1)) as nat;
        assert(S::snext(d, n, f0, x, g));
        assert(((j + 1) - 1) as nat == j);
        assert(S::sreach(d, n, g, j + 1));
        assert(((j + 2) - 1) as nat == j + 1);
        assert(S::snext(d, n, g, y, abs_fw(c)));
        assert(S::sreach(d, n, abs_fw(c), j + 2));
        assert(side_ok(c, 0));
    }
}
proof fn lemma_gen_cstep(c: Conf, who: int, s1: State, r: Option<Message>, c2: Conf)
    requires side(who), gen_step(c, who, s1, r, c2), ensures cstep(c, CStep::Gen { who }, c2), { }
// a batch made by PDC::generate_sync_messages is a sequence of such steps
pub proof fn lemma_batch(c: Conf, j: nat, who: int, s1: State, ms: Seq<Message>, k: nat)
    requires creach(c, j), side(who), batch(c.a[who], c.s[who], s1, ms, k),
    ensures creach(Conf { a: c.a, s: c.s.update(who, s1), q: c.q.update(who, c.q[who] + ms) }, j + k),
    decreases k,
{
    lemma_creach(c, j);
    let c2 = Conf { a: c.a, s: c.s.update(who, s1), q: c.q.update(who, c.q[who] + ms) };
    if k == 0 {
        assert(c.s.update(who, s1) =~= c.s); assert(c.q[who] + ms =~= c.q[who]); assert(c.q.update(who, c.q[who]) =~= c.q);
    } else {
        let a = c.a[who]; let k1 = (k - 1) as nat;
        let (s, ms0, r) = choose|s: State, ms0: Seq<Message>, r: Option<Message>| batch(a, c.s[who], s, ms0, (k - 1) as nat) && #[trigger] one_call(a, s, ms0, r, s1, ms);
        lemma_batch(c, j, who, s, ms0, k1);
        let c1 = Conf { a: c.a, s: c.s.update(who, s), q: c.q.update(who, c.q[who] + ms0) };
        assert(c1.s.update(who, s1) =~= c2.s);
        if gen_call(a, s, s1, r) && ms == (match r { Some(m) => ms0.push(m), None => ms0 }) {
            if let Some(m) = r { assert((c.q[who] + ms0).push(m) =~= c.q[who] + ms); assert(c1.q.update(who, c1.q[who].push(m)) =~= c2.q); }
            assert(c1.s[who] == s && c1.a == c.a);
            assert(gen_step(c1, who, s1, r, c2));
            lemma_gen_cstep(c1, who, s1, r, c2);
        } else { assert(cstep(c1, CStep::Patch { who }, c2)); }
        assert(((j + k) - 1) as nat == j + k1);
        assert(creach(c2, j + k));
    }
}
// The code does what the liveness theorems below assume. (1) After the timer (`timeout_tick`) come a step Timeout and then at once a step
// Gen, whose message, if there is one, is the first that is sent.
pub proof fn lemma_tick_sends(c: Conf, who: int, s: State, s1: State, ms: Seq<Message>, t: Seq<Call>) -> (cs: (Conf, Conf))
    requires conf_ok(c), side(who), timeout_call(c.s[who], s), calls(c.a[who], s, s1, ms, t),
    ensures cstep(c, CStep::Timeout { who }, cs.0), cstep(cs.0, CStep::Gen { who }, cs.1),
        cs.1 == (Conf { a: c.a, s: c.s.update(who, t[0].s1), q: match t[0].r { Some(m) => c.q.update(who, c.q[who].push(m)), None => c.q } }),
        match t[0].r { Some(m) => ms.len() > 0 && ms[0] == m, None => ms.len() == 0 },
{
    let c1 = Conf { a: c.a, s: c.s.update(who, s), q: c.q };
    let c2 = Conf { a: c.a, s: c.s.update(who, t[0].s1), q: match t[0].r { Some(m) => c.q.update(who, c.q[who].push(m)), None => c.q } };
    assert(call_at(c.a[who], t, 0));
    assert(c1.s.update(who, t[0].s1) =~= c2.s);
    assert(gen_step(c1, who, t[0].s1, t[0].r, c2));
    lemma_gen_cstep(c1, who, t[0].s1, t[0].r, c2);
    if t[0].r is Some { lemma_first_result(t); }
    if t[0].r is None { if t.len() > 1 { assert(call_at(c.a[who], t, 1)); } assert(results(t.drop_last()) =~= Seq::<Message>::empty()); }
    (c1, c2)
}
proof fn lemma_first_result(t: Seq<Call>)
    requires t.len() > 0, t[0].r is Some, ensures results(t).len() > 0, results(t)[0] == t[0].r->0,
    decreases t.len(),
{
    if t.len() > 1 {
        assert(t.drop_last()[0] == t[0]); lemma_first_result(t.drop_last());
    } else {
        assert(t.last() == t[0]); assert(results(t.drop_last()) =~= Seq::<Message>::empty());
    }
}
// (2) After a message has arrived, generate_sync_messages is exactly one step Gen (when no reset is due), as `deliver_by` assumes.
pub proof fn lemma_reply_sends(c: Conf, who: int, s1: State, ms: Seq<Message>, t: Seq<Call>)
    requires conf_ok(c), side(who), !c.s[who].needs_reset, calls(c.a[who], c.s[who], s1, ms, t),
    ensures cstep(c, CStep::Gen { who }, Conf { a: c.a, s: c.s.update(who, s1), q: c.q.update(who, c.q[who] + ms) }), ms.len() <= 1,
{
    let a = c.a[who];
    assert(call_at(a, t, 0)); assert(side_ok(c, who));
    lemma_gen_join(a, c.s[who], t[0].s1, t[0].r);
    if t.len() > 1 {
        assert(call_at(a, t, 1));
        reveal(S::reset_msg);
        let p = abs_peer(a, c.s[who]); let r = t[0].r;
        let (bloom, fake) = choose|bloom: ISet<int>, fake: bool| (abs_peer(a, t[0].s1), omsg(r)) == #[trigger] S::gen(gdeps(), N(), p, bloom, fake);
        assert(false);
    }
    assert(t.last() == t[0]); assert(t.drop_last().len() == 0); assert(results(t.drop_last()) =~= Seq::<Message>::empty());
    assert(results(t) == ms);
    let c2 = Conf { a: c.a, s: c.s.update(who, s1), q: c.q.update(who, c.q[who] + ms) };
    match t[0].r {
        Some(m) => { assert(ms =~= seq![m]); assert(c.q[who] + ms =~= c.q[who].push(m)); }
        None => { assert(ms =~= Seq::<Message>::empty()); assert(c.q[who] + ms =~= c.q[who]); assert(c.q.update(who, c.q[who]) =~= c.q); }
    }
    assert(gen_step(c, who, s1, t[0].r, c2));
    lemma_gen_cstep(c, who, s1, t[0].r, c2);
}
// SAFETY. After any steps from the start of a connection: if both sides are in the state in which generate_sync_message says "in
// sync" and stays silent, then the two documents hold the same changes.
pub proof fn theorem_code_samod_safety(c: Conf, k: nat)
    requires creach(c, k), M::report_in_sync(gdeps(), N(), abs_peer(c.a[0], c.s[0])), M::report_in_sync(gdeps(), N(), abs_peer(c.a[1], c.s[1])),
    ensures a_doc(c.a[0]) == a_doc(c.a[1]),
{ lemma_creach(c, k); S::theorem_samod_safety(gdeps(), N(), abs_fw(c), 2 * k); }

// NOTHING IS INVENTED. Change x is somewhere: applied or waiting on a side, or in a message on its way.
pub open spec fn held(a: Automerge, x: int) -> bool { a_doc(a).contains(x) || a_queue(a).contains(x) }
pub open spec fn on_way(q: Seq<Message>, x: int) -> bool { exists|j: int| 0 <= j < q.len() && chunk_set((#[trigger] q[j]).changes).contains(x) }
pub open spec fn present(c: Conf, x: int) -> bool { held(c.a[0], x) || held(c.a[1], x) || on_way(c.q[0], x) || on_way(c.q[1], x) }
// the user of one side makes change x in this step
pub open spec fn made_here(c: Conf, st: CStep, x: int, c2: Conf) -> bool { st is Edit && side(st->Edit_who) && exists|a1: Automerge| #[trigger] edit_step(c, st->Edit_who, a1, x, c2) }
// a change that was nowhere before a step and is somewhere after it was made by the user in this step
pub proof fn lemma_nothing_new(c: Conf, st: CStep, c2: Conf, x: int)
    requires conf_ok(c), cstep(c, st, c2), present(c2, x), !present(c, x), ensures made_here(c, st, x, c2),
{
    assert(side_ok(c, 0) && side_ok(c, 1));
    match st {
        CStep::Gen { who } => {
            let (s1, r) = choose|s1: State, r: Option<Message>| gen_step(c, who, s1, r, c2);
            lemma_gen_join(c.a[who], c.s[who], s1, r);
            assert(!on_way(c2.q[who], x)) by {
                if on_way(c2.q[who], x) {
                    let j = choose|j: int| 0 <= j < c2.q[who].len() && chunk_set((#[trigger] c2.q[who][j]).changes).contains(x);
                    if j < c.q[who].len() { assert(c2.q[who][j] == c.q[who][j]); } else { assert(c2.q[who][j] == r->Some_0); }
                    assert(false);
                }
            }
            assert(c2.q[1 - who] == c.q[1 - who]);
        }
        CStep::Recv { who, ok } => {
            let (a1, s1, r) = choose|a1: Automerge, s1: State, r: Result<(), AutomergeError>| (r is Ok) == ok && #[trigger] recv_step(c, who, a1, s1, r, c2);
            let msg = c.q[1 - who][0];
            assert(!chunk_set(msg.changes).contains(x)) by { if chunk_set(msg.changes).contains(x) { assert(on_way(c.q[1 - who], x)); } }
            assert(c2.a[who] == a1); assert(c2.a[1 - who] == c.a[1 - who]);
            assert(!held(a1, x)) by { if r is Ok { assert(abs_peer(a1, s1).queue == a_queue(a1)); } }
            lemma_pop_way(c.q, 1 - who, x);
        }
        CStep::Drop { who } => { lemma_pop_way(c.q, 1 - who, x); }
        CStep::Edit { who } => {
            let (a1, ch) = choose|a1: Automerge, ch: int| #[trigger] edit_step(c, who, a1, ch, c2);
            assert(ch == x);
        }
        CStep::Reconnect => { assert(!on_way(Seq::<Message>::empty(), x)); }
        _ => { }
    }
}
proof fn lemma_pop_way(q: Seq<Seq<Message>>, i: int, x: int)
    requires q.len() == 2, i == 0 || i == 1, q[i].len() > 0, !on_way(q[0], x), !on_way(q[1], x), ensures !on_way(pop(q, i)[0], x), !on_way(pop(q, i)[1], x),
{
    let v = pop(q, i)[i];
    if on_way(v, x) { let j = choose|j: int| 0 <= j < v.len() && chunk_set((#[trigger] v[j]).changes).contains(x); assert(v[j] == q[i][j + 1]); assert(false); }
}
// THEOREM. In any session (losses, failing reads, restarts and new connections included), every change that is somewhere after k steps was
// there at the start or was made by a user in one of the steps.
pub proof fn theorem_code_nothing_invented(cs: Seq<Conf>, sts: Seq<CStep>, k: nat, x: int)
    requires k < cs.len(), k <= sts.len(), c_init(cs[0]), forall|i: int| 0 <= i < k ==> cstep(cs[i], #[trigger] sts[i], cs[i + 1]), present(cs[k as int], x),
    ensures held(cs[0].a[0], x) || held(cs[0].a[1], x) || exists|i: int| 0 <= i < k && made_here(cs[i], #[trigger] sts[i], x, cs[i + 1]),
    decreases k,
{
    if k > 0 {
        let i = k - 1;
        lemma_run_reach(cs, sts, i as nat); lemma_creach(cs[i], i as nat);
        assert(cstep(cs[i], sts[i], cs[i + 1]));
        if present(cs[i], x) { theorem_code_nothing_invented(cs, sts, i as nat, x); } else { lemma_nothing_new(cs[i], sts[i], cs[i + 1], x); }
    }
}
proof fn lemma_run_reach(cs: Seq<Conf>, sts: Seq<CStep>, k: nat)
    requires k < cs.len(), k <= sts.len(), c_init(cs[0]), forall|i: int| 0 <= i < k ==> cstep(cs[i], #[trigger] sts[i], cs[i + 1]), ensures creach(cs[k as int], k),
    decreases k,
{ if k > 0 { lemma_run_reach(cs, sts, (k - 1) as nat); assert(cstep(cs[k - 1], sts[k - 1], cs[k as int])); } }

// ---- liveness: an endless run of the code
pub struct CRun { pub c: spec_fn(nat) -> Conf, pub st: spec_fn(nat) -> CStep }
pub open spec fn crun_at(r: CRun, k: nat) -> bool { cstep((r.c)(k), (r.st)(k), (r.c)(k + 1)) && live_step((r.c)(k), (r.st)(k), (r.c)(k + 1)) }
pub open spec fn crun(r: CRun) -> bool { forall|k: nat| #[trigger] crun_at(r, k) }
// the same run in the session model: step k of the code is steps 2k and 2k + 1 there
pub open spec fn sim_at(r: CRun, k: nat, p: (SStep, SStep)) -> bool { sim((r.c)(k), (r.st)(k), (r.c)(k + 1), p.0, p.1) }
pub open spec fn pair(r: CRun, k: nat) -> (SStep, SStep) { choose|p: (SStep, SStep)| #[trigger] sim_at(r, k, p) }
pub open spec fn lift(r: CRun) -> T::Run {
    T::Run {
        f: |j: nat| if j % 2 == 0 { abs_fw((r.c)(j / 2)) } else { S::sapply(gdeps(), N(), abs_fw((r.c)(j / 2)), pair(r, j / 2).0) },
        s: |j: nat| if j % 2 == 0 { pair(r, j / 2).0 } else { pair(r, j / 2).1 },
    }
}
// i's timer fires in step k, and the code answers with generate_sync_message
// samod's own conditions for that call are not in this file and were only read (ready.rs, request.rs, PeerDocConnection::can_send):
// - a side that has the document, does not announce it and has heard nothing stays silent;
// - a side that asks for the document sends its request once. Request::on_sync_timeout makes it ask again after a timeout, so that
//   the silent side above hears something in the end. `ctimer` is assumed from then on.
// This is not proved, but tested with every order of events in small cases: samod-core/src/actors/small_cases.rs.
pub open spec fn cfires(r: CRun, k: nat, i: int) -> bool { (r.st)(k) == (CStep::Timeout { who: i }) && (r.st)(k + 1) == (CStep::Gen { who: i }) }
pub open spec fn cfires_after(r: CRun, i: int, m: nat) -> bool { exists|k: nat| k >= m && #[trigger] cfires(r, k, i) }
pub open spec fn ctimer(r: CRun, i: int) -> bool { forall|m: nat| #[trigger] cfires_after(r, i, m) }
proof fn lemma_pair(r: CRun, k: nat)
    requires crun(r), conf_ok((r.c)(0)),
    ensures conf_ok((r.c)(k)), sim((r.c)(k), (r.st)(k), (r.c)(k + 1), pair(r, k).0, pair(r, k).1), crun_at(r, k),
    decreases k,
{
    if k > 0 { lemma_pair(r, (k - 1) as nat); lemma_cstep((r.c)((k - 1) as nat), (r.st)((k - 1) as nat), (r.c)(k)); }
    assert(crun_at(r, k));
    let c = (r.c)(k); let st = (r.st)(k); let c2 = (r.c)(k + 1);
    lemma_cstep(c, st, c2);
    let (x, y) = choose|x: SStep, y: SStep| sim(c, st, c2, x, y);
    assert(sim_at(r, k, (x, y)));
}
// from step m on the two documents hold the same changes
pub open spec fn equal_from(r: CRun, m: nat) -> bool { forall|k: nat| k >= m ==> a_doc((#[trigger] (r.c)(k)).a[0]) == a_doc((r.c)(k).a[1]) }
// LIVENESS. The run starts in any state that a session of this code can reach. From then on there are no edits, no restarts and no
// loss of waiting changes. Both timers keep firing, each at its own pace, and the timer messages of each side keep getting through
// (`link_fair`, part 19; everything else may be lost). Then from some step on the two documents hold the same changes.
pub proof fn theorem_code_samod_timers_live(r: CRun, k0: nat)
    requires creach((r.c)(0), k0), crun(r), ctimer(r, 0), ctimer(r, 1), T::link_fair(lift(r), 0), T::link_fair(lift(r), 1),
    ensures exists|m: nat| equal_from(r, m),
{
    let d = gdeps(); let n = N(); let l = lift(r);
    lemma_creach((r.c)(0), k0);
    assert((l.f)(0) == abs_fw((r.c)(0)));
    assert forall|j: nat| #[trigger] T::rstep(d, n, l, j) by {
        let k = j / 2; lemma_pair(r, k);
        if j % 2 == 0 { assert((j + 1) % 2 == 1 && (j + 1) / 2 == k); } else { assert((j + 1) % 2 == 0 && (j + 1) / 2 == k + 1); }
    }
    assert forall|i: int| 0 <= i < 2 implies #[trigger] T::timer_keeps_firing(l, i) by {
        assert(ctimer(r, i));
        assert forall|m: nat| #[trigger] T::fires_after(l, i, m) by {
            assert(cfires_after(r, i, m));
            let k = choose|k: nat| k >= m && #[trigger] cfires(r, k, i);
            let j = 2 * k + 1;
            lemma_pair(r, k); lemma_pair(r, k + 1);
            assert(j % 2 == 1 && j / 2 == k && (j + 1) % 2 == 0 && (j + 1) / 2 == k + 1);
            assert(T::fires(l, j as nat, i));
        }
    }
    T::theorem_samod_own_timers_live(d, n, l, 2 * k0);
    let m = choose|m: nat| T::agree_from(l, m);
    assert forall|k: nat| k >= m implies a_doc((#[trigger] (r.c)(k)).a[0]) == a_doc((r.c)(k).a[1]) by {
        let j = 2 * k;
        assert(j % 2 == 0 && j / 2 == k);
        assert(!T::differ((l.f)(j as nat)));
    }
    assert(equal_from(r, m));
}

// ---- samod as it is without the timeout option, on a connection that loses nothing
// One delivery: a side receives the oldest message, and then generate_sync_message is called.
pub open spec fn deliver_by(c: Conf, who: int, mid: Conf, c2: Conf) -> bool { cstep(c, CStep::Recv { who, ok: true }, mid) && cstep(mid, CStep::Gen { who }, c2) }
pub open spec fn delivery(c: Conf, c2: Conf) -> bool { exists|who: int, mid: Conf| #[trigger] deliver_by(c, who, mid, c2) }
// no message on its way carries SYNC_RESET (only prepare_request leads to such messages)
pub open spec fn plain_q(q: Seq<Message>) -> bool { forall|j: int| 0 <= j < q.len() ==> !msg_sr(#[trigger] q[j]) }
pub open spec fn plain(c: Conf) -> bool { conf_ok(c) && plain_q(c.q[0]) && plain_q(c.q[1]) }
proof fn lemma_fake(d: M::Deps, n: int, p: M::Peer, bloom: ISet<int>, fake: bool)
    requires !p.needs_reset, ensures S::gen(d, n, p, bloom, fake) == S::gen(d, n, p, bloom, false), { }
proof fn lemma_delivery(c: Conf, c2: Conf)
    requires plain(c), delivery(c, c2), !abs_fw(c).peers[0].needs_reset, !abs_fw(c).peers[1].needs_reset,
    ensures plain(c2), L::dstep(gdeps(), N(), abs_fw(c), abs_fw(c2)),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2);
    let (who, mid) = choose|who: int, mid: Conf| #[trigger] deliver_by(c, who, mid, c2);
    let y0 = 1 - who;
    lemma_cstep(c, CStep::Recv { who, ok: true }, mid); lemma_cstep(mid, CStep::Gen { who }, c2);
    assert(side_ok(c, 0) && side_ok(c, 1) && side_ok(mid, 0) && side_ok(mid, 1));
    // receive
    let (a1, s1, r) = choose|a1: Automerge, s1: State, r: Result<(), AutomergeError>| (r is Ok) == true && #[trigger] recv_step(c, who, a1, s1, r, mid);
    let msg = c.q[y0][0]; let m = abs_msg(msg); let p = f.peers[who]; let p1 = abs_peer(a1, s1); let g = abs_fw(mid);
    assert(!msg_sr(msg));
    assert(p1 == M::recv(d, n, p, m, p1.doc));
    lemma_recv_join(c.a[who], c.s[who], msg, a1, s1, r);
    lemma_abs_side(c, who, a1, s1); lemma_abs_pop(c.q[y0]);
    assert(g.q =~= f.q.update(y0, f.q[y0].subrange(1, f.q[y0].len() as int)));
    assert(S::abs_w(f).net[y0].contains(m)) by { assert(f.q[y0].contains(m)); }
    assert(S::sguard(d, n, f, SStep::Recv { who, s2: p1.doc }));
    assert(S::ms1(d, n, f, who, p1.doc) == g);
    // generate
    let (s2, r2) = choose|s2: State, r2: Option<Message>| gen_step(mid, who, s2, r2, c2);
    let a = mid.a[who];
    assert(a == a1 && mid.s[who] == s1);
    lemma_gen_join(a, s1, s2, r2);
    let (bloom, fake) = choose|bloom: ISet<int>, fake: bool| p1.doc.difference(M::closure(d, n, p1.shared_heads)).subset_of(bloom)
        && (abs_peer(a, s2), omsg(r2)) == #[trigger] S::gen(d, n, p1, bloom, fake);
    assert(!p1.needs_reset);
    lemma_fake(d, n, p1, bloom, fake);
    lemma_abs_side(mid, who, a, s2); assert(mid.a.update(who, a) =~= mid.a);
    if let Some(m2) = r2 { lemma_abs_push(mid.q[who], m2); assert(out_wf(r2)); }
    assert(S::ms(d, n, f, who, p1.doc, bloom).q =~= f2.q);
    assert(S::ms(d, n, f, who, p1.doc, bloom) == f2);
    assert(S::msok(d, n, f, who, p1.doc, bloom));
    assert(plain_q(c2.q[0]) && plain_q(c2.q[1]));
}
pub open spec fn delivery_at(cs: Seq<Conf>, i: int) -> bool { delivery(cs[i], cs[i + 1]) }
proof fn lemma_deliveries(cs: Seq<Conf>, i: int, e: nat, k: nat)
    requires cs.len() > 0, plain(cs[0]), M::wf(gdeps(), N()), L::xreach(gdeps(), N(), abs_fw(cs[0]), e, k), 0 <= i < cs.len(),
        forall|j: int| 0 <= j < cs.len() - 1 ==> #[trigger] delivery_at(cs, j),
    ensures plain(cs[i]), L::vinv(gdeps(), N(), abs_fw(cs[i])), i > 0 ==> L::dstep(gdeps(), N(), abs_fw(cs[i - 1]), abs_fw(cs[i])),
    decreases i,
{
    if i == 0 { L::lemma_xreach(gdeps(), N(), abs_fw(cs[0]), e, k); } else {
        lemma_deliveries(cs, i - 1, e, k);
        assert(delivery_at(cs, i - 1));
        lemma_delivery(cs[i - 1], cs[i]);
        L::lemma_dstep(gdeps(), N(), abs_fw(cs[i - 1]), abs_fw(cs[i]));
    }
}
// LIVENESS without timeouts. Start in any state that part 18 describes (`xreach`: after the first messages of a connection, any
// deliveries, and at most e edits). Then only a bounded number of deliveries can follow, and when no message is left the two documents
// hold the same changes.
pub proof fn theorem_code_samod_plain_live(cs: Seq<Conf>, e: nat, k: nat)
    requires cs.len() > 0, plain(cs[0]), L::xreach(gdeps(), N(), abs_fw(cs[0]), e, k), forall|j: int| 0 <= j < cs.len() - 1 ==> #[trigger] delivery_at(cs, j),
    ensures cs.len() - 1 <= L::live_bound(2 + e, S::phi(N(), S::abs_w(abs_fw(cs[0])))),
        cs.last().q[0].len() == 0 && cs.last().q[1].len() == 0 ==> a_doc(cs.last().a[0]) == a_doc(cs.last().a[1]),
        // if a message is left, then receive_sync_message is proved for it (but for `a_fits`), and the model can go on
        plain(cs.last()), cs.last().q[0].len() > 0 || cs.last().q[1].len() > 0 ==> exists|fw2: FW| L::dstep(gdeps(), N(), abs_fw(cs.last()), fw2),
{
    let d = gdeps(); let n = N(); let ws = Seq::new(cs.len(), |i: int| abs_fw(cs[i]));
    assert(side_ok(cs[0], 0)); assert(M::wf(a_deps(cs[0].a[0]), a_n(cs[0].a[0])));
    assert forall|i: int| 0 <= i < ws.len() - 1 implies #[trigger] L::dok(d, n, ws, i) by { lemma_deliveries(cs, i + 1, e, k); }
    lemma_deliveries(cs, cs.len() - 1, e, k);
    L::theorem_samod_plain_live(d, n, ws, e, k);
    assert(ws.last() == abs_fw(cs.last()));
}

// The code reaches such states: after the first message of both sides, ...
pub proof fn lemma_code_first(c: Conf, s0: State, r0: Option<Message>, c1: Conf, s1: State, r1: Option<Message>, c2: Conf)
    requires c_init(c), gen_step(c, 0, s0, r0, c1), gen_step(c1, 1, s1, r1, c2),
    ensures plain(c2), L::xreach(gdeps(), N(), abs_fw(c2), 0, 0), M::wf(gdeps(), N()),
{
    let d = gdeps(); let n = N(); let f = abs_fw(c);
    assert(creach(c, 0)); lemma_creach(c, 0);
    lemma_gen_cstep(c, 0, s0, r0, c1); lemma_gen_cstep(c1, 1, s1, r1, c2);
    lemma_cstep(c, CStep::Gen { who: 0 }, c1); lemma_cstep(c1, CStep::Gen { who: 1 }, c2);
    let ba = lemma_gen_model(c, 0, s0, r0, c1);
    assert(c1.s[1] == c.s[1] && c1.a == c.a);
    let bb = lemma_gen_model(c1, 1, s1, r1, c2);
    lemma_is_fresh(c.s[0], false, c.a[0], c.s[0]); lemma_is_fresh(c.s[1], false, c.a[1], c.s[1]);
    assert(a_wf(c.a[0]) && a_wf(c.a[1]));
    assert(abs_q(Seq::<Message>::empty()) =~= Seq::<M::Msg>::empty());
    assert(S::s_init(f, d, n));
    L::lemma_first_is_start(d, n, f);
    assert(S::ginit_ok(d, n, f, ba, bb));
    assert(abs_fw(c2) == S::ginit(d, n, f, ba, bb));
}
// ... and after each further delivery.
pub proof fn lemma_code_next(c: Conf, c2: Conf, e: nat, k: nat)
    requires plain(c), M::wf(gdeps(), N()), L::xreach(gdeps(), N(), abs_fw(c), e, k), delivery(c, c2),
    ensures plain(c2), L::xreach(gdeps(), N(), abs_fw(c2), e, k + 1),
{
    L::lemma_xreach(gdeps(), N(), abs_fw(c), e, k);
    lemma_delivery(c, c2);
    assert(((k + 1) - 1) as nat == k);
    assert(L::xstep(gdeps(), N(), abs_fw(c), e, abs_fw(c2), e));
}
// a generate of a side without needs_reset, as a step of the model with fake = false
proof fn lemma_gen_model(c: Conf, who: int, s1: State, r: Option<Message>, c2: Conf) -> (bloom: ISet<int>)
    requires conf_ok(c), side(who), gen_step(c, who, s1, r, c2), !c.s[who].needs_reset,
    ensures S::sguard(gdeps(), N(), abs_fw(c), SStep::Gen { who, bloom, fake: false }),
        abs_fw(c2) == S::sapply(gdeps(), N(), abs_fw(c), SStep::Gen { who, bloom, fake: false }),
        match r { Some(m) => !msg_sr(m), None => true },
{
    let d = gdeps(); let n = N(); let f = abs_fw(c); let f2 = abs_fw(c2); let a = c.a[who]; let p = abs_peer(a, c.s[who]);
    assert(side_ok(c, 0) && side_ok(c, 1));
    lemma_gen_join(a, c.s[who], s1, r);
    let (bloom, fake) = choose|bloom: ISet<int>, fake: bool| p.doc.difference(M::closure(d, n, p.shared_heads)).subset_of(bloom)
        && (abs_peer(a, s1), omsg(r)) == #[trigger] S::gen(d, n, p, bloom, fake);
    lemma_fake(d, n, p, bloom, fake);
    lemma_abs_side(c, who, a, s1); assert(c.a.update(who, a) =~= c.a);
    if let Some(m) = r { lemma_abs_push(c.q[who], m); assert(out_wf(r)); }
    let x = SStep::Gen { who, bloom, fake: false };
    assert(S::sapply(d, n, f, x).q =~= f2.q);
    assert(S::sapply(d, n, f, x) == f2);
    bloom
}
}
