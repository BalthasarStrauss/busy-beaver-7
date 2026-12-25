(* RRBA7_2054.v — 1 machine-checked BB(7) RRBA proofs (shard 2054) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2054_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_1LE0LD_1LF0LB_1LB---_1RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
