(* RRBA7_1388.v — 5 machine-checked BB(7) RRBA proofs (shard 1388) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1388_00 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE1LD_1LB0LG_0RA1LF_1LA1LC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1388_01 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_0RC1RA_1RF0LE_1RD1LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1388_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RE_1LE0RG_0LF0RC_1RA0LE_0LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1388_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RE_1LD1LE_1LA0RC_0LB0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1388_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RA_0LE0LD_1RE0RC_1LG1LA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
