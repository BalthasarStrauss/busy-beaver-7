(* RRBA7_3282.v — 1 machine-checked BB(7) RRBA proofs (shard 3282) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3282_00 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RG_1LA1LE_0RB1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
