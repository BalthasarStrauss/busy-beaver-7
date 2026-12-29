(* RRBA7_3941.v — 5 machine-checked BB(7) RRBA proofs (shard 3941) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3941_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_1RC0LC_---1LF_1RA1LG_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3941_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF0RD_1LB1RE_0LC1RA_1RA0LF_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3941_02 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_0LC---_1RA0LB_1RG0LB_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3941_03 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD1LG_0LE1RC_1LF---_0LA1LB_1RC0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3941_04 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RE_1RE1RF_0LB1LE_0RA1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
