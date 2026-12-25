(* RRBA7_1092.v — 1 machine-checked BB(7) RRBA proofs (shard 1092) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1092_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RA0LE_0RF1LD_1RF0RA_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
