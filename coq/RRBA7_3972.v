(* RRBA7_3972.v — 5 machine-checked BB(7) RRBA proofs (shard 3972) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3972_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LB_---1LE_1RF0LG_1RB1RE_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3972_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RC_---1LE_1LC1RA_1RB1RG_1RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3972_02 : ~halts (TM_from_str "1RB0LE_1LC0LA_1RD1LB_0LF0RE_1LG0RC_0LA0RB_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3972_03 : ~halts (TM_from_str "1RB0LF_0RC1LB_0RD0LG_0RE---_1LF0RG_0LA1LA_1RF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3972_04 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1RB_1LE1RE_0RC0LF_1LD1LA_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
