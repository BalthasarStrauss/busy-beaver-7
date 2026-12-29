(* RRBA7_4207.v — 5 machine-checked BB(7) RRBA proofs (shard 4207) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4207_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LE0LF_0RD0RG_1LA0LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4207_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE1LE_1LA0LD_1RA0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4207_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RG_0RE1LD_1RF0LG_1RG1LE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4207_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RC_1LA1RE_0LA---_1RG0RG_1RB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4207_04 : ~halts (TM_from_str "1RB0LD_1RC1RC_0RD0RG_1LE0RF_0LA0LD_1RG---_1LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
