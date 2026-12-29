(* RRBA7_4123.v — 5 machine-checked BB(7) RRBA proofs (shard 4123) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4123_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RF_0LF1LE_1LA0LD_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4123_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RA_1RE1LF_1RF---_1LA0LG_0RG1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4123_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_1RA0RE_0LC---_1RC1RD_1LE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4123_03 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RD_1RE0LA_0RF0LC_1LC1RG_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4123_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RF_1RA0RG_1RC1LE_1RD1LC_0RC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
