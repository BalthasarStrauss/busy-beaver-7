(* BR7_Base.v — Shared BB(7) Backwards Reasoning framework built on ccz181078/busycoq PR #126 *)
From BusyCoq Require Export BB72 BackwardsReasoning.

Module BR7 := BackwardsReasoning BB72.

Lemma prove_br7 : forall (tm : BR7.Flip.Compute.TM.TM) (n : nat),
  BR7.verify_backwards tm n = true ->
  ~BR7.Flip.Compute.TM.halts tm BR7.Flip.Compute.TM.c0.
Proof.
  intros tm n H.
  exact (BR7.verify_backwards_correct tm n H).
Qed.
