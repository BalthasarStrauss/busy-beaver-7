(* RRBA7_4122.v — 5 machine-checked BB(7) RRBA proofs (shard 4122) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4122_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LF_0RB1RD_1LA1LA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4122_01 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RF_1LF1LE_0RA1RG_1RE1LE_0RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4122_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LE_0RG1RA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4122_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA0LE_1LE1LD_1LA1LF_1RG1RF_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4122_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RE_1LA0LE_0RB1RF_0LD1RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
