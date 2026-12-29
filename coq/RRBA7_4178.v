(* RRBA7_4178.v — 5 machine-checked BB(7) RRBA proofs (shard 4178) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4178_00 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LE_1LE1RF_0LB0RG_1RB1RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4178_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LA_1RE1LC_0RB0RF_0RG1RA_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4178_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LE_0LA1RB_1RF0RA_0LG---_1LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4178_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_0RE0LE_1LC1RC_0RC1RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4178_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1LG_1LE0RF_1LA0LD_0RB1RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
