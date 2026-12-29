(* RRBA7_3780.v — 5 machine-checked BB(7) RRBA proofs (shard 3780) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3780_00 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD---_1LE1LF_1RG0LF_1LD0RA_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3780_01 : ~halts (TM_from_str "1RB1RG_0RC1RG_0LD---_0LE0RF_1RF1LE_0RA1LG_0RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3780_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RD_0RE0RG_1LF0LA_1LB0LD_1LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3780_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RA_0RF---_0LG0RB_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3780_04 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD1RG_1LC0RE_1LF0RG_1LF0LA_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
