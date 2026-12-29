(* RRBA7_3752.v — 5 machine-checked BB(7) RRBA proofs (shard 3752) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3752_00 : ~halts (TM_from_str "1RB0RB_1LC0RD_1RD0LC_0RE1RA_0LB0RF_1LG1RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3752_01 : ~halts (TM_from_str "1RB1LD_1LC---_1RD0LC_1RE1RG_0RD1LF_1LG1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3752_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA1RC_0LC1LG_1RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3752_03 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RG_1LD1LA_---1RF_0RB1RD_1RF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3752_04 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_0RC0RF_0LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
