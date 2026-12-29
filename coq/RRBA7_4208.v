(* RRBA7_4208.v — 5 machine-checked BB(7) RRBA proofs (shard 4208) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4208_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LC_1RA0LE_0LC0RD_1RG0RF_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4208_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1LA_1LE0LC_0RA1RF_0LD0RG_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4208_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LF0RD_---1RE_0RB0LF_1LG1LA_1RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4208_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_1LA1LA_1LA0LD_0RB1RD_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4208_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0RE_1LC---_1LA1LF_0LA0RE_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
