(* RRBA7_3838.v — 5 machine-checked BB(7) RRBA proofs (shard 3838) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3838_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_0RF1LD_0RE0LF_1LF1RA_0LA1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3838_01 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LA_1RE1RA_0LF1RF_1LD0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3838_02 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0LA_1RE1LF_1RF1RG_0LD0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3838_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RC_1RE0LD_0LF0RG_1RD1LC_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3838_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE1RA_1RD0LA_0RG---_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
