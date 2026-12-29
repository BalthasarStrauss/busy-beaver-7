(* RRBA7_3657.v — 5 machine-checked BB(7) RRBA proofs (shard 3657) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3657_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RA_0LE0LD_1RF0RB_0LA---_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3657_01 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_0RE1RA_0LF0RG_1RG0LG_0RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3657_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0RD_1LG0LE_1LA0LF_1RG1LD_0RE1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3657_03 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LA0LD_0RE1LD_0RF0LC_1LB0RB_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3657_04 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0RC_1LC0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
