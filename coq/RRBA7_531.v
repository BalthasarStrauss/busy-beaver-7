(* RRBA7_531.v — 5 machine-checked BB(7) RRBA proofs (shard 531) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_531_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD0LC_1RE1RD_0LA1RF_0LG---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_531_01 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD1RA_1LA0LD_0RF0RB_1RA1RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_531_02 : ~halts (TM_from_str "1RB0LE_1RC1LE_1LD0RE_0LF1LB_1LF0RC_0LA1RG_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_531_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RD0LC_1LB0RE_0RF1RA_0LG1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_531_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1RE0RG_1RF1RC_1LA---_0RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
