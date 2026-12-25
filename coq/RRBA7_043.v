(* RRBA7_043.v — 5 machine-checked BB(7) RRBA proofs (shard 43) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_043_00 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD1LG_1RE0LE_1LA0RF_1RD1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_043_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0RB_1RC0LE_1LE0LF_0LG1RD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_043_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1RF_1RE0LA_1LC0RA_0RE0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_043_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RF_0RD1RE_1LC1RB_---1LG_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_043_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0LB1LF_1RB1RD_0LC1RE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
