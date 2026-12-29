(* RRBA7_4037.v — 5 machine-checked BB(7) RRBA proofs (shard 4037) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4037_00 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RA_0RG0LE_0LD1LF_1LD---_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4037_01 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RE_---0LB_1LF1RD_1RG0RB_1LE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4037_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF0LC_0RB0LG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4037_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF0LC_0RB0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4037_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF0LC_1LA---_0RB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
