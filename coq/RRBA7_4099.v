(* RRBA7_4099.v — 5 machine-checked BB(7) RRBA proofs (shard 4099) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4099_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD0LC_0LE1LF_1RA1RG_---1LB_0LG0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4099_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RE1RB_1RB1LD_0LC0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4099_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RB_0RE0RE_1LF0RF_0LA1RD_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4099_03 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LE_0RE0LF_1LG1RF_0RD0RF_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4099_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1LE1LC_0RE1LA_1RA0RF_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
