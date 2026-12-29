(* RRBA7_3445.v — 10 machine-checked BB(7) RRBA proofs (shard 3445) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3445_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LC0LD_0LE1LD_1LF0RB_0RF1RG_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1LE1LG_0RB0LB_1RG---_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_02 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD0LG_1RE0RC_1LF1LG_---0LA_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1RD_1LE0RB_1LF1LD_1RE1LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_04 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF0LC_1RB1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_05 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RA0LD_1RE0LG_1RF0LG_1RB1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA0LA_1RA1LG_0RG0RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_07 : ~halts (TM_from_str "1RB1RC_1LA0LE_0LF1RD_1LE0RC_1LG1LD_1LB---_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_08 : ~halts (TM_from_str "1RB1LC_0LC1LA_1LE1LD_1LA0RG_1RF1LB_0LE1RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3445_09 : ~halts (TM_from_str "1RB---_1LC0LG_0LA1LD_1RE1LB_0LD1RF_1LG0RE_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
