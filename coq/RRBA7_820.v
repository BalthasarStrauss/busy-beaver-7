(* RRBA7_820.v — 5 machine-checked BB(7) RRBA proofs (shard 820) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_820_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0LG_1LA1LF_1RF1RB_1LC0LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_820_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE0RD_1RF0RA_1LC1LF_1LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_820_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LF_1RE0LG_1LA1LC_1LE0RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_820_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE1LG_0LA1LC_1LC1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_820_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF1RB_1LF1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
