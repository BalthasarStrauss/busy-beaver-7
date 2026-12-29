(* RRBA7_4106.v — 5 machine-checked BB(7) RRBA proofs (shard 4106) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4106_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RA_1RE0LD_1LB0RA_0RE0LC_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4106_01 : ~halts (TM_from_str "1RB0RG_1RC1LC_1RD0LE_1LB0RA_1RF1LE_0LA0LB_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4106_02 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RE_---0LB_1LF1RD_1RG0RB_1RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4106_03 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RB_1RF0LE_1LA1LD_0LD0RD_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4106_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RF_1RF1LD_0RB0LG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
