(* RRBA7_553.v — 5 machine-checked BB(7) RRBA proofs (shard 553) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_553_00 : ~halts (TM_from_str "1RB1LB_1LC0LC_0RD0LB_1RF0RE_1RA1RG_0LA1RD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_553_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LB_1LA1LE_1LD0LD_0LA0RF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_553_02 : ~halts (TM_from_str "1RB---_1LC1LB_1LG1RD_---1RE_0RF0RE_1RC0LB_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_553_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LE0LD_1RC1LC_1RF1LA_1LD1RF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_553_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1RD_0RB1LA_1LD0LD_1RE0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
