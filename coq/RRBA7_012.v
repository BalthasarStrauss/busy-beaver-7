(* RRBA7_012.v — 5 machine-checked BB(7) RRBA proofs (shard 12) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_012_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0LE_0LD1RF_1LE0RG_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_012_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_1LB1LG_0RE1LF_1LD0LB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_012_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RB_0LD0LE_0LF1RA_0LG0RB_1RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_012_03 : ~halts (TM_from_str "1RB---_0RC0RD_0RD1LA_1RE0LC_1LF0RE_1LG1LD_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_012_04 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_1LE0RA_0RF0LE_1RC0RA_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
