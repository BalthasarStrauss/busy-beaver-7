(* RRBA7_3822.v — 5 machine-checked BB(7) RRBA proofs (shard 3822) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3822_00 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE1LB_1RF0LC_1LG1RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3822_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_1RE0RB_1RA1RF_1RD---_0LA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3822_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LC_0LE1LD_1RF0LG_1RG1RA_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3822_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LE_1RA1RD_0RF0LE_0LD0RG_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3822_04 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD1RE_0LE---_1LA1LE_0RG1LF_0LG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
