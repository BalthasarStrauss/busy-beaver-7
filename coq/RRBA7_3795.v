(* RRBA7_3795.v — 5 machine-checked BB(7) RRBA proofs (shard 3795) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3795_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LF_1LF1RE_1RB0RD_0LE0LG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3795_01 : ~halts (TM_from_str "1RB1RA_0LC0LF_1RE0LD_1LB1LD_0RA1RG_0RC0RB_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3795_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD0RA_1LE0LD_0LB1LB_0RF0LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3795_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1RC_0LE0LA_0RE1LF_1RG1LD_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3795_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE1RA_1RC1RF_1RG0RB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
