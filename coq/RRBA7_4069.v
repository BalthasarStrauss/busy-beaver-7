(* RRBA7_4069.v — 5 machine-checked BB(7) RRBA proofs (shard 4069) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4069_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RG0LD_1LE1LB_0RF0RA_0RG0LB_0LD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4069_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LD_1LE0LG_0RF0LE_0LB1RF_1RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4069_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_1LE---_0LB0LG_0LG0RB_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4069_03 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_0RE1RA_0LB1RF_0RG0RD_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4069_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0RG1LE_0LC1LA_1RG0RE_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
