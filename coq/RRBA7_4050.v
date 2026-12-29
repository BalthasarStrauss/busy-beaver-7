(* RRBA7_4050.v — 5 machine-checked BB(7) RRBA proofs (shard 4050) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4050_00 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD1LF_1LB0RE_0LA1RF_1LG---_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4050_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LG_1LE0RE_0RG0LF_1RE0RB_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4050_02 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD0RF_1LA---_0RF0LA_0RA0RG_1RE1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4050_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LA1RB_0LG1RF_1RE0RD_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4050_04 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_0LC0RE_1RF1LD_1RA0RG_0RD1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
