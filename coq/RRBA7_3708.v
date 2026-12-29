(* RRBA7_3708.v — 5 machine-checked BB(7) RRBA proofs (shard 3708) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3708_00 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD---_1LA1LG_0RG0LF_0RB1LF_0RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3708_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD0LC_0LE0LE_1RA1LB_0LG1RA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3708_02 : ~halts (TM_from_str "1RB---_0LC1LF_0RF0LD_1LE1RC_1LB0LB_1RG0LA_1LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3708_03 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0LE_0LE1RF_0RG1LF_1RG0LC_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3708_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LE_0RF1RF_1LE0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
