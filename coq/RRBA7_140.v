(* RRBA7_140.v — 5 machine-checked BB(7) RRBA proofs (shard 140) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_140_00 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD0RA_1LE1LF_0LA0LD_1RG1RB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_140_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE1LF_1RA1LB_1LE1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_140_02 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RB_1RF0RE_---1LC_1LB1RG_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_140_03 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RG1LD_1RE0LF_1LF0RE_1LC---_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_140_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1LC_1LA0LF_1LD0LA_0LG1RC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
