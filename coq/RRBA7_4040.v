(* RRBA7_4040.v — 5 machine-checked BB(7) RRBA proofs (shard 4040) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4040_00 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD1RF_1RA1LE_0LA0RA_0LE0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4040_01 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LA1RF_1LB0LE_1LA1RC_0RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4040_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB---_0LB0LE_0RG1RC_1RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4040_03 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB---_1RA0LB_0RG1RC_1RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4040_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_1LE1LD_0LA0LG_1LD0RF_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
