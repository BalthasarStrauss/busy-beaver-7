(* RRBA7_325.v — 5 machine-checked BB(7) RRBA proofs (shard 325) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_325_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_0RB0LG_1LB1RF_1RC0RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_325_01 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1RD_1RG0RC_0LF0LE_1RA0RG_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_325_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0RB0LB_1RF1RG_1RG0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_325_03 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD1RA_1LE0LD_1LB0LC_0RG0RC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_325_04 : ~halts (TM_from_str "1RB1LF_1LC1LA_---1LD_1RE0LB_0LF0LA_1RG0LE_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
