(* RRBA7_1474.v — 1 machine-checked BB(7) RRBA proofs (shard 1474) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1474_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1LD_1RA1LE_1RB0LB_0RG1LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
