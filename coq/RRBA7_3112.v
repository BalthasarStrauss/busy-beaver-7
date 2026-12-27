(* RRBA7_3112.v — 1 machine-checked BB(7) RRBA proofs (shard 3112) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3112_00 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD0RF_1LA1LC_1RF---_0LG1RC_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
