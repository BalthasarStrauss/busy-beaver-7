(* RRBA7_3898.v — 5 machine-checked BB(7) RRBA proofs (shard 3898) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3898_00 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD---_1RE1RG_1LB0LF_1RD1LF_1LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3898_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA0LB_1RD0RG_1LB1RA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3898_02 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB1RA_0RG0LE_0LA1LE_1LA0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3898_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RG1LD_0LE0LC_1RF1LB_1RA---_0RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3898_04 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RE_---0LB_1LF1RD_1RG0RB_1LG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
