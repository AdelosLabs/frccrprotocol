(* FR-CCR: batches and every other action kind inside the bound (A4 part 1), machine-checked in EasyCrypt.

   Setting. The commitment and the reveal are over the encoded action, a byte string; the program decodes the revealed
   bytes and executes what they decode to (programs/frccr: Action::decode on the revealed bytes, the commitment checked
   over those same bytes). Ledger.ec and Protocol.ec bound the probability that executed bytes are other than bytes
   the owner committed to. What turns that into a statement about actions is the codec property

     roundtrip:  for every well-formed action a (the grammar's rules, encoding at most 1,024 bytes),
                 decode (encode a) = Some a,

   which is an assumption here. It is checked on the Rust codec by the Kani harnesses action_roundtrip_* in
   crates/frccr-kani (bounded: fixed-size kinds, Invoke up to 2 accounts and 4 data bytes, batches of 2, Solo) and
   tested on 100,000 generated actions and 74,509 accepted mutations in crates/frccr-core/tests/encoding.rs.

   Lemma (executes_requested). If the executed bytes are the encoding of an owner request a, the executed action is a.
   Lemma (batch_items_exact). For a requested batch, the executed action is a batch with the same items in the same
   order: nothing added, dropped, reordered or changed.
   Lemma (refused_is_not_forged). Bytes that decode to nothing execute nothing: a malformed or oversized action costs
   an attempt (liveness) and is never a forgery. *)

require import AllCore List.

type header.
type item.
type kind = [ Single of item | Batch of item list ].
type action = { hd : header; kd : kind }.
type bytes.

op enc : action -> bytes.
op dec : bytes -> action option.
op wf : action -> bool.

axiom roundtrip (a : action) : wf a => dec (enc a) = Some a.

(* what the program executes for revealed bytes: the decoded action, or nothing *)
op executes (tau : bytes) : action option = dec tau.

lemma executes_requested (a : action) (tau : bytes) : wf a => tau = enc a => executes tau = Some a.
proof. by move => hw ->; rewrite /executes roundtrip. qed.

lemma batch_items_exact (h : header) (items : item list) (tau : bytes) (x : action) :
  wf {| hd = h; kd = Batch items |} => tau = enc {| hd = h; kd = Batch items |} => executes tau = Some x =>
  x.`hd = h /\ x.`kd = Batch items.
proof.
move => hw ht hx; have := executes_requested _ _ hw ht; rewrite hx => /someI -> /=.
by split.
qed.

lemma refused_is_not_forged (tau : bytes) : dec tau = None => executes tau = None.
proof. by rewrite /executes. qed.
