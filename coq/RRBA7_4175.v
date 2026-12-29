(* RRBA7_4175.v — 5 machine-checked BB(7) RRBA proofs (shard 4175) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4175_00 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1RA_1RE1RF_0LB1LE_0RG0RD_1RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4175_01 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_0LE0LG_1LG1LF_0LD0LB_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4175_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RF_1LE1RC_0LG0LB_1LG0RC_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4175_03 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA0LD_0RE0LG_1LD0RF_1LB0RB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4175_04 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD0RB_0RE0LF_1LF---_1LA1RG_0RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
