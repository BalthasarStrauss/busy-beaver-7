(* RRBA7_1214.v — 1 machine-checked BB(7) RRBA proofs (shard 1214) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1214_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RA0RB_0RG---_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
