(* RRBA7_459.v — 14 machine-checked BB(7) RRBA proofs (shard 459) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_459_00 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RG_1LA1RD_1LB0LF_1RD---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_01 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0LA_1LE0RC_---1LF_1LB0LC_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LG_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_03 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0LF0LC_0RF0RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LB1RD_0RE1RC_1LF0RD_0LG0LB_1LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_05 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LD1RB_0LG1LE_0LF---_1RA1RG_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LG_0RF---_0RB0RD_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RB_1LC1LE_1LG0LA_0RB0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_08 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RG1RE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB0LG_1RA1LA_0RA1LB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LE0LD_1RE1LB_0LA0RB_1RG---_1LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_11 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_0LE1RF_1RG0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_12 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF1LG_---0RA_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_459_13 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RA_0RE1RG_1LF1LA_1RE0RC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
