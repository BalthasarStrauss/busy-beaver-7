(* RRBA7_3865.v — 5 machine-checked BB(7) RRBA proofs (shard 3865) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3865_00 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE0LD_0LC0RG_0LF0RA_1RF0RB_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3865_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0RA_0RG0LE_0LB1LF_1LD1LA_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3865_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_1RA1RF_0LF0RB_1LD1LC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3865_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0RE_1LE1RA_0LA1LF_0LE0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3865_04 : ~halts (TM_from_str "1RB1RF_1LC1RC_1LA0RD_0RG0RE_0LC---_1RD1LG_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
