(* RRBA7_1386.v — 5 machine-checked BB(7) RRBA proofs (shard 1386) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1386_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RA1LC_1RA1RE_1LF0RA_1RD0LF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1386_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1386_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LF0LA_1RG0RD_1RF1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1386_03 : ~halts (TM_from_str "1RB0LC_1LC0LA_0RD0LB_0RF1RE_1RD0LB_0RG---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1386_04 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1LC_1RE1RG_1LF1RA_1LC0LF_0RE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
