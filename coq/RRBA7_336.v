(* RRBA7_336.v — 12 machine-checked BB(7) RRBA proofs (shard 336) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_336_00 : ~halts (TM_from_str "1RB1LF_1RC0LC_0RD1RF_1RE0LA_1LA0LB_1LE1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_01 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LD0RG_1LE1LD_1RA1LC_0RA0LE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1RD_1LE0RD_1LC1RA_1RE1RG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_1LE0RA_1LF1RB_1RC1LD_0LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_04 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RG1LD_0LE0RA_1RF---_0RG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_05 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RB_1LB0LC_0LG0LF_1LA1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_06 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE1LA_1LD1RE_1LG1LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE1LG_0LD1RF_1LB0RE_1LB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_08 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RA_0RF1LE_1LC0LF_1LE1RG_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_09 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD0RG_1LE0LA_---0LF_1LA1LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_10 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD1RF_0RC1LE_1LB0LD_1RG0RB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_336_11 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
