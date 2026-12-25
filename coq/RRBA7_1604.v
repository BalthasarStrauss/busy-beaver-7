(* RRBA7_1604.v — 1 machine-checked BB(7) RRBA proofs (shard 1604) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1604_00 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_0LE0LB_1LD1RF_0LG1RG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
