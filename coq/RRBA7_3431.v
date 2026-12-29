(* RRBA7_3431.v — 11 machine-checked BB(7) RRBA proofs (shard 3431) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3431_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RD0LB_1RG0LE_0LF1RD_1LG1LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_01 : ~halts (TM_from_str "1RB0RD_0LC0LE_0LD1LC_1RD0RA_1RC1LF_1LG---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0LC0LG_0RA---_0RC1LD_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LB0LD_0RE0RB_1RA1RG_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_04 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD1RA_0LF1LE_0RC0LF_0LB1LF_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_05 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LA0RD_1RE0LE_1LF0RB_1LG0RD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RE_1LE0LG_1LA1RA_---0LG_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_1RA0LC_1RE0RA_1RG1LC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_08 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1LA0LC_0RF1RA_0LF0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB0LE_0RF1LB_1RG---_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3431_10 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0LG_1LA1RF_0RD0LA_0RF1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
