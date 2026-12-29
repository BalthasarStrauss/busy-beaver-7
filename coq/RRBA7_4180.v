(* RRBA7_4180.v — 5 machine-checked BB(7) RRBA proofs (shard 4180) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4180_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1RE_0LE0RG_1RF0LC_1LB0RB_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4180_01 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD1LC_1LE0RF_1LB1LF_0LA0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4180_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1LD1RA_1LA---_1LF0LG_0LC0LB_0RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4180_03 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LF0RD_1LA1RD_1LB1RA_1RD---_0LA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4180_04 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_0RE0LC_0LF0RA_1RG---_0RG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
