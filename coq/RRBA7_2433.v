(* RRBA7_2433.v — 1 machine-checked BB(7) RRBA proofs (shard 2433) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2433_00 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RA_---1LE_1RC0LB_1RG0LA_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
