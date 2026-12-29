(* RRBA7_4159.v — 5 machine-checked BB(7) RRBA proofs (shard 4159) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4159_00 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1LE_1LE1RF_0LB0LC_0RA0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4159_01 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RE_1RE1RF_0LB1LE_0RA0RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4159_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD0RF_1LA0RE_---0LF_1LC0RD_0LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4159_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LG1LD_0RE0LF_1LF1RA_0LA0RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4159_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LC_0RE0LF_1LE1RA_0LC1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
