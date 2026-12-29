(* RRBA7_3808.v — 5 machine-checked BB(7) RRBA proofs (shard 3808) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3808_00 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LA_0RE1RA_0LB1RF_0RG---_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3808_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_1RD0RA_1LB---_0RC1LF_0LG0LC_1LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3808_02 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RF1RD_1LE1RD_0LC0LE_0RA1RA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3808_03 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD1RE_1LB0RG_1RD1RA_0LD---_1LF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3808_04 : ~halts (TM_from_str "1RB1LC_1LC0RG_1RB1LD_0RE1LF_---1RF_1LD0LA_1RA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
