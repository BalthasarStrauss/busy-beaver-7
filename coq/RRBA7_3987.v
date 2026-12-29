(* RRBA7_3987.v — 5 machine-checked BB(7) RRBA proofs (shard 3987) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3987_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LB_0LE0LB_0LB---_0RF1RG_1LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3987_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LF_0LA0RE_1LC1LA_1RG0RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3987_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD0RE_0LE0RG_1LC1LF_1LD---_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3987_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA1LB_0RA0LC_1LE1RF_0RG0RD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3987_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RF0RD_1LG0LE_1LB0RC_0RE1LA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
