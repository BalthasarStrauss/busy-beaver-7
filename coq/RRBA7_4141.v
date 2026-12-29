(* RRBA7_4141.v — 5 machine-checked BB(7) RRBA proofs (shard 4141) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4141_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_1RE1LG_1LF0RD_0RB0LE_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4141_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LD0RF_1RD1LE_1LA0LD_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4141_02 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_1RF1LC_1RG0RF_0RC0LA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4141_03 : ~halts (TM_from_str "1RB1RE_0RC0LF_1RD0RB_1RE1RC_1LF---_1LG1LF_1RC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4141_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0LD_1LE1LA_1RF1LG_---0RA_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
