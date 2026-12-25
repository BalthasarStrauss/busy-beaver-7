(* RRBA7_508.v — 5 machine-checked BB(7) RRBA proofs (shard 508) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_508_00 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_1RF0RE_1RD1LC_1LA1RE_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_508_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF0LG_---0RB_0RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_508_02 : ~halts (TM_from_str "1RB1RA_1RC1RG_0RD---_1LE0RB_1LF0RD_1RA1LD_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_508_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RD0LC_1LA---_1LD1RF_1RA0RG_0LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_508_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_1RF1LD_1RG0RF_0LG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
