(* RRBA7_3813.v — 5 machine-checked BB(7) RRBA proofs (shard 3813) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3813_00 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LG0LD_1LA1LD_1RF0RB_1LB0LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3813_01 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RE0RD_1LB1RC_1LA1LD_1RE0LB_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3813_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LE1LG_0LE1RF_1LA0RD_0RG0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3813_03 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA0LB_0RE1RF_1RF1RE_0LG1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3813_04 : ~halts (TM_from_str "1RB1RA_0LC0RA_---0LD_1LE1LD_1LA0LF_0RG0RE_1RG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
