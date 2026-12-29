(* RRBA7_3982.v — 5 machine-checked BB(7) RRBA proofs (shard 3982) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3982_00 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LB1LD_1LE1RE_0RA0LD_1RG0LC_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3982_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_---1RD_0RE0RB_1LD0LF_1LG0LD_1RB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3982_02 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_1LE1LD_1RB0LG_---1RC_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3982_03 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0RA_0LE---_1RA0LF_0LD1LB_0RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3982_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LC0RA_1LE0RF_0LA0LD_1RC0RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
