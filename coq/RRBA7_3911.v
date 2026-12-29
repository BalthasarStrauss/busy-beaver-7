(* RRBA7_3911.v — 5 machine-checked BB(7) RRBA proofs (shard 3911) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3911_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1LA0RG_1RA0LG_1RD1RE_1LC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3911_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RD0LC_0LB1RF_0RD1RA_1LB0RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3911_02 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RG_1LE1LG_---1RF_1LG1LA_1RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3911_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA0RD_1LB1RF_1RF---_1RA0RD_1RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3911_04 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD1RB_1RF1RE_0RD---_1LA0LD_1LB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
