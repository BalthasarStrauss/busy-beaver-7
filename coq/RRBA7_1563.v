(* RRBA7_1563.v — 1 machine-checked BB(7) RRBA proofs (shard 1563) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1563_00 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD1RC_1LE0RB_0LE1LF_0LA1RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
