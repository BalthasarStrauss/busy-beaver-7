(* RRBA7_960.v — 5 machine-checked BB(7) RRBA proofs (shard 960) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_960_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1LC_1RG1RE_1LF0RA_1RC0LF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_960_01 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_960_02 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA1RA_1RE---_0RF1RB_1LG1RE_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_960_03 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RF0LE_0LF0LB_1RG1LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_960_04 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_1RG---_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
