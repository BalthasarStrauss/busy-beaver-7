(* RRBA7_4179.v — 5 machine-checked BB(7) RRBA proofs (shard 4179) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4179_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RG1LD_1LE0LC_1LF---_1RB1LD_1LB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4179_01 : ~halts (TM_from_str "1RB0LD_1LC1RC_1RF0RD_1LF0LE_1LA---_0LG0RF_0RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4179_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RC_1LE0LF_0RF0LB_0RD0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4179_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RF_1RD1LE_1LA0LD_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4179_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RA_1LC1LG_0LF1LE_1RE0LD_1LC0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
