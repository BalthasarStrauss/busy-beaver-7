(* RRBA7_1231.v — 1 machine-checked BB(7) RRBA proofs (shard 1231) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1231_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RA_0LA1LD_1RG0LB_0RE---_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
