(* RRBA7_141.v — 5 machine-checked BB(7) RRBA proofs (shard 141) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_141_00 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LB0RA_1LG1LF_0LD0LF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_141_01 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD1RD_1LE1RA_0RC0LF_0RC0LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_141_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_141_03 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RG_0RE0LC_1LF1RD_0LB0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_141_04 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0LF_1LA1LE_1LD0LD_0LA0RF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
