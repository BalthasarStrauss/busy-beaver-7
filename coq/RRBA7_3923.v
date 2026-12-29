(* RRBA7_3923.v — 5 machine-checked BB(7) RRBA proofs (shard 3923) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3923_00 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LB_1LA1RA_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3923_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LB_1RB1LG_0RE1LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3923_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RE0LD_1LC1LB_0LG0RA_0RE0RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3923_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RB_0LA1RE_1LA1LE_---1RG_1LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3923_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RG_1LE1LE_1LA1RF_---0LG_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
