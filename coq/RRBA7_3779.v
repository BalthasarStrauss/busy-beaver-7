(* RRBA7_3779.v — 5 machine-checked BB(7) RRBA proofs (shard 3779) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3779_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LB_1LE---_1RA1LF_0LG0LD_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3779_01 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0LA_0RE1LG_1LF1RF_1LB0RE_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3779_02 : ~halts (TM_from_str "1RB1LD_0LC1RF_1LE0LD_1LC0RG_1LA0RE_0RA0LE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3779_03 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0LE_1RE0LC_1LG1RF_0RD0RA_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3779_04 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RC_1RE0LG_1LA1LF_1LD0LA_0LE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
