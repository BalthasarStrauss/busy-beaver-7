(* RRBA7_3971.v — 5 machine-checked BB(7) RRBA proofs (shard 3971) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3971_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_0RE0LF_1RD1LA_0LG1LD_0RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3971_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LG_0RE0LF_0RA0LF_1RA1LE_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3971_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0LD_0RE---_1LA1LE_1RG0RB_0RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3971_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LE1LE_1LA0RE_0LD0LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3971_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LA1LD_0LE1LA_1RB1RG_0LF0RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
