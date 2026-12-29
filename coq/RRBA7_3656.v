(* RRBA7_3656.v — 5 machine-checked BB(7) RRBA proofs (shard 3656) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3656_00 : ~halts (TM_from_str "1RB1LB_0LC1LC_0LA0LD_0RE1LE_1RF---_1RG0RF_1LG1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3656_01 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF1LD_0RE0LD_0LB1LC_1RA0RF_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3656_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1LG_1RE1LF_0LA0RF_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3656_03 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RA_1LE0LD_1LB0RF_0RG1LE_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3656_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RA0RE_1RG1RF_1RC0RE_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
