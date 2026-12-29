(* RRBA7_3663.v — 5 machine-checked BB(7) RRBA proofs (shard 3663) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3663_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LC1LA_1RA1LF_1RB0RG_1LG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3663_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RF_1RF1LE_0RD1LD_1RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3663_02 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD1RD_1LA0RE_0RB1RD_1LA1LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3663_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE1RA_0LF0LE_1RG0RD_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3663_04 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD1LF_1RE0RD_1LC1LA_1LG0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
