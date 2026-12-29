(* RRBA7_4161.v — 5 machine-checked BB(7) RRBA proofs (shard 4161) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4161_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LD_0RE0LE_1RG1LF_0LC---_1LG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4161_01 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF1RG_0RB0LA_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4161_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF---_1LA0LA_0RB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4161_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RF_0LE---_1LB0RG_1RE1RA_1LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4161_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LG_1LE1RE_0LF0LE_1LA1LF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
