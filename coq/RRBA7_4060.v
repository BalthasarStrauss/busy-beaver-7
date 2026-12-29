(* RRBA7_4060.v — 5 machine-checked BB(7) RRBA proofs (shard 4060) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4060_00 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RF_---1LB_0LB0LG_0LA0RA_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4060_01 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD1RE_1RF0LC_0LD0RG_1RA0RF_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4060_02 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LD1RG_0LA0RE_---1RF_1LF0LC_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4060_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_1LF0RB_1RD0RF_1LA0LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4060_04 : ~halts (TM_from_str "1RB1LE_0LC1LC_1LD1LB_1RE1LG_1RB0RF_1RA1RE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
