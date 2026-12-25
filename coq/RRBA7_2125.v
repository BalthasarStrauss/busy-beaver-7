(* RRBA7_2125.v — 5 machine-checked BB(7) RRBA proofs (shard 2125) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2125_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF1RG_0LB1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2125_01 : ~halts (TM_from_str "1RB---_1LC1RA_1RD1LC_1RB1RE_1RA1RF_1LG0RD_1RE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2125_02 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_0LE---_1RA0LF_0LE0LG_1RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2125_03 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RF_1LA1LE_---1LA_1LG0LF_1LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2125_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LC_1RE0LG_1LF0LF_0RB1LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
