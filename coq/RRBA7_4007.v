(* RRBA7_4007.v — 5 machine-checked BB(7) RRBA proofs (shard 4007) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4007_00 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LC_1LC1RG_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4007_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LF_1RB0LG_1LB0LC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4007_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LF_1LA0RC_1LG1RF_0LD0LG_1LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4007_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0RD_0LA1RE_1LA0RC_1LG---_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4007_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LC_0RE0LG_1RA0LD_---1RD_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
