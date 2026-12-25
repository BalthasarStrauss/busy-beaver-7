(* RRBA7_323.v — 5 machine-checked BB(7) RRBA proofs (shard 323) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_323_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1RD_0RB1LA_1LD0LD_1RE0LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_323_01 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LC0RC_1LF0LG_1RA1LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_323_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RD0LC_1LE1LG_1LA1RE_1LD0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_323_03 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LD1LC_1RE1LB_0RA0RE_---1RG_1RE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_323_04 : ~halts (TM_from_str "1RB1LA_0LC0RF_0LE1LD_1LB0LG_1LF---_1RA1RF_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
