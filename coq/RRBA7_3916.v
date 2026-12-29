(* RRBA7_3916.v — 5 machine-checked BB(7) RRBA proofs (shard 3916) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3916_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LA_1RE1RA_0LC1RF_1RD0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3916_01 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0LA_0RE0LG_1LF1RF_1LB0RE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3916_02 : ~halts (TM_from_str "1RB1LE_0LC1LC_1LD1LB_1RE0LG_1RB0RF_1RA1RE_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3916_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_0LE1LE_1LA0RF_1LG0RB_0LG1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3916_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1RG0LA_1LF0LF_1LG0LD_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
