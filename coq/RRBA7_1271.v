(* RRBA7_1271.v — 1 machine-checked BB(7) RRBA proofs (shard 1271) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1271_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1LE0LD_1LA0LB_1RB1RA_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
