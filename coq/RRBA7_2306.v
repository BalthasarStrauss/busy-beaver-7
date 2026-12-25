(* RRBA7_2306.v — 1 machine-checked BB(7) RRBA proofs (shard 2306) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2306_00 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RG0RF_1LD1LG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
