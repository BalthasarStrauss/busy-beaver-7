(* RRBA7_3839.v — 5 machine-checked BB(7) RRBA proofs (shard 3839) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3839_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0LE_0LC1RA_0RA1LF_0LG1LC_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3839_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE0LD_1LB1LA_1RF1LD_---0RA_0RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3839_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_0LA1LD_1RB0LF_1LC1RA_0LA0LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3839_03 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE1LD_1LE0LG_0RA---_1LG1RA_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3839_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD0RA_0LE---_1RD1LF_0LA1LA_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
