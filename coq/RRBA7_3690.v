(* RRBA7_3690.v — 5 machine-checked BB(7) RRBA proofs (shard 3690) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3690_00 : ~halts (TM_from_str "1RB1RA_0LC1RF_0RB1LD_1RA0LE_1LC1RB_0RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3690_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_1LD0LC_1RB0LF_---1RA_1LG0LA_1LB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3690_02 : ~halts (TM_from_str "1RB0LA_0RC1LF_0LD0RG_0RE0LF_1LF---_1LA0RD_0RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3690_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0LB_0LG1LE_0LA1RF_0RB1RE_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3690_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LE1LA_1LC1RE_1RB0RD_0LE0LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
