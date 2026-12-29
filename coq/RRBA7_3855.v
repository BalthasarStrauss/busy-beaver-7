(* RRBA7_3855.v — 5 machine-checked BB(7) RRBA proofs (shard 3855) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3855_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1RB1RE_0RF---_1RG1LF_1RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3855_01 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RF1LD_1LE1LG_0RF0RB_---1RA_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3855_02 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RB1LD_0RE0LF_1LF1RA_0LA1LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3855_03 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_0LE0LC_0RF1LE_0RA1RA_1RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3855_04 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RF_1LB0RE_1LG1RD_1RD1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
