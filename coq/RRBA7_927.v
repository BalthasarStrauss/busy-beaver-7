(* RRBA7_927.v — 5 machine-checked BB(7) RRBA proofs (shard 927) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_927_00 : ~halts (TM_from_str "1RB0LD_0LC0LA_---1LD_1RE0LG_0RF1LE_1RB1RF_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_927_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA0RB_0RB1LC_0LF1LG_1RA0LC_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_927_02 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LA1RD_0RB0LC_1RF0LD_0RG---_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_927_03 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RF_0LA1LE_---1LF_1LA0RC_0RF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_927_04 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD0RG_1LE1RC_0LA0LE_1RA0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
