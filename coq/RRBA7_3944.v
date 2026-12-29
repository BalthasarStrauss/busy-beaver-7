(* RRBA7_3944.v — 5 machine-checked BB(7) RRBA proofs (shard 3944) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3944_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB0LF_1LE0LD_1RA0LC_0LB0RF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3944_01 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RA_1LE0RC_0LA0LF_1RA0RC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3944_02 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_1RA0LE_1LB0LF_1LD1RC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3944_03 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LD0RG_1RA0RA_---0LF_1RG1LF_1RE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3944_04 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LE_1RB1RD_1LA0LF_0RD1RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
