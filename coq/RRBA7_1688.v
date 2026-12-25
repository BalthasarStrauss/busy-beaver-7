(* RRBA7_1688.v — 1 machine-checked BB(7) RRBA proofs (shard 1688) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1688_00 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA1LD_1LC1LE_1RF0LC_1LB0RF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
