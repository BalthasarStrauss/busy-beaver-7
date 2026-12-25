(* RRBA7_1991.v — 1 machine-checked BB(7) RRBA proofs (shard 1991) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1991_00 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RB_0LE0RB_0LF0LA_1LA0LG_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
