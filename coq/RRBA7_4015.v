(* RRBA7_4015.v — 5 machine-checked BB(7) RRBA proofs (shard 4015) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4015_00 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LA_1LE0RG_---1LF_1LC1LG_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4015_01 : ~halts (TM_from_str "1RB1LC_0RC---_1RD0LA_1LE0RG_---1LF_1LC1LG_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4015_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RC_1LE1LG_1LB---_1RA0RF_0LE0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4015_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RG_---1RE_0LF1LF_1RB1LC_0RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4015_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_1LF0RB_1RD0RF_1LA0LC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
