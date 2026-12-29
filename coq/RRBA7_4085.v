(* RRBA7_4085.v — 5 machine-checked BB(7) RRBA proofs (shard 4085) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4085_00 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RF0LD_0LE1LA_0RC1LG_1LD0RF_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4085_01 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LF1LD_1RA0LD_1RC0RF_0RG0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4085_02 : ~halts (TM_from_str "1RB1RC_0LA1LC_1RD0RA_0LE1LE_1LF1LD_1RC0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4085_03 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0LD_1LE1LC_0RF1LD_1RD0RG_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4085_04 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RB0LB_1LE0RF_0LB---_0RG1RF_0RA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
