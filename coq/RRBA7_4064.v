(* RRBA7_4064.v — 5 machine-checked BB(7) RRBA proofs (shard 4064) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4064_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RG1RD_1LC1LE_0LC0LF_1RA1LD_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4064_01 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RG1RD_1LE1RC_1LA0LE_1RC---_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4064_02 : ~halts (TM_from_str "1RB1RC_1RC1LG_0LD0RA_---1LE_1LC0LF_1LB0LF_1RE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4064_03 : ~halts (TM_from_str "1RB1RD_0LB0RC_1RD1RB_1LE1RF_1LA0LD_1LE1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4064_04 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RF_0LE---_0LA1LE_0RG0RA_0RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
