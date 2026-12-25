(* RRBA7_1118.v — 1 machine-checked BB(7) RRBA proofs (shard 1118) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1118_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE1LE_1LA1LG_1RA0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
