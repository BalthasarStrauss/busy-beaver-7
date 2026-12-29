(* RRBA7_3956.v — 5 machine-checked BB(7) RRBA proofs (shard 3956) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3956_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD---_1RE1RD_1LB0RB_0LG0RD_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3956_01 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0RA_0RB1LB_1LC0RF_1LE1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3956_02 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LG1LA_1LF1RE_1RB0RD_0LE0RB_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3956_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD0RD_0RB1RE_1LA---_1LG1LA_0LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3956_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LA0RD_1LE1RC_0LC---_1RC1RG_1RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
