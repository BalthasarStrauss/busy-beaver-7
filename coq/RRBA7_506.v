(* RRBA7_506.v — 5 machine-checked BB(7) RRBA proofs (shard 506) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_506_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RB1LD_1RA1RG_0RF0RB_0LD0RD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_506_01 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1RF_1LE1RA_1LF0LE_1RF1LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_506_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1LD_1LA1RG_1RF0RB_1RA---_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_506_03 : ~halts (TM_from_str "1RB0RA_0LB0LC_1LD1LF_1RD1RE_1RA---_1LG1LB_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_506_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA0LF_0RC0RG_1LC0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
