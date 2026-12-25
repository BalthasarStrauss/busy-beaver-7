(* RRBA7_551.v — 10 machine-checked BB(7) RRBA proofs (shard 551) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_551_00 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RF1LD_0LE1LG_0LC1RF_1RE---_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_01 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RF0LD_0LE1LE_1LF---_1LA0RG_1RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_1RB0LG_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RA_1LE0LG_---0LF_1LA1RB_1RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_04 : ~halts (TM_from_str "1RB---_0RC1RE_0LD1RF_0LE0LB_1RA0RF_1LD0RG_0LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LD0LD_0RE1LG_1LF1RA_1LC0RD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RF_0LA0LE_1LC1LE_---0RA_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_1LE1LF_1RB1LG_0RB0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RB1LD_1RE0LG_1LF1RA_0RG0LA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_551_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0LE1LG_1LF0RG_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
