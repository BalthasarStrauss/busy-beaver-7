(* RRBA7_303.v — 5 machine-checked BB(7) RRBA proofs (shard 303) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_303_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_0LF1LA_0RG1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_303_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RA0LD_1LE1LG_0RF0LC_0LD0RC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_303_02 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RD_1RA1LB_1LA1RF_1RG0RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_303_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LE0LD_0RB0LF_0LA0LG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_303_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1LG_1LA1LF_---1LD_1RG0LD_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
