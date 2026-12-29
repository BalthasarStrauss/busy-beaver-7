(* RRBA7_3860.v — 5 machine-checked BB(7) RRBA proofs (shard 3860) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3860_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RE0LD_1LE0LB_1RA0RC_1LG0RE_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3860_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RE1LG_1RA0RF_1RB---_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3860_02 : ~halts (TM_from_str "1RB0RF_0LC1RC_0LE0RD_1LC---_1LF0LC_1RG1RC_0RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3860_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RE_1RF1LC_0RG0LD_0LB0RE_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3860_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE1LA_1RF0RA_1RB0RE_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
