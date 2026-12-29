(* RRBA7_4052.v — 5 machine-checked BB(7) RRBA proofs (shard 4052) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4052_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LA---_1LA0LG_0RB1RE_1RG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4052_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD0RF_1LE1LD_1RC0LE_1RC0RB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4052_02 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RD1LC_1LA0LE_1LB1RF_0RC---_0LA1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4052_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0LE_1LA0RF_0LA0LD_1RG---_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4052_04 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA0RD_1RE---_1RC1RE_1LE0LG_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
