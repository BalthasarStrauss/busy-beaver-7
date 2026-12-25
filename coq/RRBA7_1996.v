(* RRBA7_1996.v — 1 machine-checked BB(7) RRBA proofs (shard 1996) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1996_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LF1LE_1RC---_1LE0LG_0LA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
