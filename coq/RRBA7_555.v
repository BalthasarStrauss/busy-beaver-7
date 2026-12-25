(* RRBA7_555.v — 5 machine-checked BB(7) RRBA proofs (shard 555) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_555_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LD0LC_0RE0RB_1LF1RG_1RA1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_555_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_0LG0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_555_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RF0LG_1LD0LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_555_03 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LG_1LE1LG_0LA1LF_0LG0LE_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_555_04 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE---_1LA1LF_1RE0LD_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
