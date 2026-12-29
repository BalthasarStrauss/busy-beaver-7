(* RRBA7_4117.v — 5 machine-checked BB(7) RRBA proofs (shard 4117) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4117_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RF1RB_0LA0LE_0LB1LG_0RE1RG_1RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4117_01 : ~halts (TM_from_str "1RB---_1LC1RE_1RB0LD_1LC0LG_0RF0RG_0RC0LG_1RA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4117_02 : ~halts (TM_from_str "1RB---_1RC0RD_1RD1LC_0RE0LE_1RF0LC_1LD1RG_0RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4117_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RE_0LG0LE_1LC0RA_0RC0RB_1RB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4117_04 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RE1LG_0RF0LF_1LB0RB_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
