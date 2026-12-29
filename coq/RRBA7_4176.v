(* RRBA7_4176.v — 5 machine-checked BB(7) RRBA proofs (shard 4176) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4176_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LF1LD_1LA1LG_1LB0RD_0RD0RC_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4176_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LG1LD_1LA1LF_1LB0LF_0RG---_0RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4176_02 : ~halts (TM_from_str "1RB0LB_0LC1RE_---1LD_1RA1RF_0RF0LA_1RA0RG_1LG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4176_03 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LB0LD_1LE1LF_1RF0LC_0RC0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4176_04 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LA1LC_0LG0RE_1RD1RF_0RB1RB_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
