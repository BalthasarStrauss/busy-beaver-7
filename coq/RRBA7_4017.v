(* RRBA7_4017.v — 5 machine-checked BB(7) RRBA proofs (shard 4017) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4017_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LA0LD_1RE1LC_0RC0RB_0LG0RE_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4017_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_1RA---_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4017_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC1LF_1RB---_1RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4017_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LC0RD_0RE---_1LF0RB_0LF1RG_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4017_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LF_0RD0LE_1LF1LD_1RB1LA_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
