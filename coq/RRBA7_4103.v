(* RRBA7_4103.v — 5 machine-checked BB(7) RRBA proofs (shard 4103) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4103_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0LC_1RA0LE_0LA0LG_0LA0LC_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4103_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_0RB1LE_0LC0LC_0RA0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4103_02 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD1LG_1LA0LF_0LG0LC_1RG1LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4103_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RE1RD_---0LA_1LB1RF_1RG1RA_1RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4103_04 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RA0LD_1RE0LF_1RA---_0LG1LC_1RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
