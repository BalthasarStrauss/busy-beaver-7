(* RRBA7_3691.v — 5 machine-checked BB(7) RRBA proofs (shard 3691) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3691_00 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RD0LB_0RC1RE_1RA0RF_1RG---_0LG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3691_01 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RF_1LE1LF_0LA0LB_1LD0RG_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3691_02 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF0LD_0RE0LG_1LD1LC_1RB0LF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3691_03 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD0RD_0LA---_1RF0LG_1RB1RE_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3691_04 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RE1LD_0LE---_1RF0LB_1LB0RF_1LE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
