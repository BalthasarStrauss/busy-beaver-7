(* RRBA7_570.v — 5 machine-checked BB(7) RRBA proofs (shard 570) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_570_00 : ~halts (TM_from_str "1RB0LB_0RC0RE_1RD0LF_1LE1RC_1LC0LE_1RF1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_570_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RG0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_570_02 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0RA_1LB0LC_1LC0LE_1RA0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_570_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LA_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_570_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LC0LD_0RE1LE_1LF0LC_1RA---_1RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
