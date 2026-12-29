(* RRBA7_3671.v — 5 machine-checked BB(7) RRBA proofs (shard 3671) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3671_00 : ~halts (TM_from_str "1RB0LA_1LB1RC_0RG0RD_1LE1RC_0LF1LB_1RA1LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3671_01 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RG_0RF0LE_0LA1RE_1RA1RC_0RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3671_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RB_1RA1RG_1RF0LA_1RG0LF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3671_03 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1LC_0LC0LF_0RG1LG_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3671_04 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RG_0LD0RE_0LF---_1LA0RB_0RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
