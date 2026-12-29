(* RRBA7_3863.v — 5 machine-checked BB(7) RRBA proofs (shard 3863) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3863_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD0LF_1LG1LE_0LC0LA_0LA0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3863_01 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1RC_0LE0RE_1RC1LA_0LB0LA_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3863_02 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD1RE_1LE---_0RF0LE_1RG1RE_0LA1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3863_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD1LE_1LC0RE_1LG1RF_---0LC_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3863_04 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD---_0LB1LE_1RG1LF_0RD0LF_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
