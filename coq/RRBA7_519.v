(* RRBA7_519.v — 5 machine-checked BB(7) RRBA proofs (shard 519) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_519_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RA_0LA1LD_0LG0RF_---0RE_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_519_01 : ~halts (TM_from_str "1RB0LA_1RC0LG_0LD0RB_1RE1LD_1LA1RF_1RD0RE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_519_02 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA---_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_519_03 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RC_1LA1LE_1RG1LF_0LB---_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_519_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_0LD1LA_---1LF_1LG0LC_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
