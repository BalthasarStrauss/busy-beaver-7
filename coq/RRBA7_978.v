(* RRBA7_978.v — 5 machine-checked BB(7) RRBA proofs (shard 978) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_978_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LD0LC_1RE0RB_1RD1RF_1LB---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_978_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB---_0RE0LB_0LB1RF_1RD0RA_0LE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_978_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LA_0LE0LD_0RF0LA_0RA---_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_978_03 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RG_1LE0LD_1RB0LG_1RC1RF_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_978_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LE_0LC1LA_1LF1RE_1RE0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
