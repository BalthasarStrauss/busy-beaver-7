(* RRBA7_1439.v — 1 machine-checked BB(7) RRBA proofs (shard 1439) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1439_00 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RF_1LE0RB_0LB0LG_1LD1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
