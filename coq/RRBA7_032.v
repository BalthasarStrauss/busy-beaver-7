(* RRBA7_032.v — 5 machine-checked BB(7) RRBA proofs (shard 32) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_032_00 : ~halts (TM_from_str "1RB0LA_0LC---_1LD1LC_1RE0RC_1RG1RF_0RA0RE_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_032_01 : ~halts (TM_from_str "1RB0LA_0LC1LA_---0LD_1LE0RG_1RF1LB_1RD1LF_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_032_02 : ~halts (TM_from_str "1RB0LA_0LC1RF_---0RD_1RE1RB_1LF0RG_1RC0LG_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_032_03 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1LF_0LF1LC_1RC1LB_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_032_04 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD1RC_1LE1RF_0RF0LF_0RA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
