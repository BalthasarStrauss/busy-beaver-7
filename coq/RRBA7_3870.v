(* RRBA7_3870.v — 5 machine-checked BB(7) RRBA proofs (shard 3870) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3870_00 : ~halts (TM_from_str "1RB0LE_1LC0LC_0LA1LD_1RE0LC_1LB1LF_---1RG_1RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3870_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LA1LC_1LB0LF_1LA1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3870_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD1RF_0LF1LA_1LD0RC_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3870_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1RE0LC_0RE1LA_0LG0RE_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3870_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LG1LA_1LF1RE_1RB0RD_0LE0RB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
