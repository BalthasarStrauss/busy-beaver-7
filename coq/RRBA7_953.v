(* RRBA7_953.v — 5 machine-checked BB(7) RRBA proofs (shard 953) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_953_00 : ~halts (TM_from_str "1RB0RC_1LC1LB_0RE1LD_1RE0LG_---0RF_1RA1RA_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_953_01 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LE1LC_1LA0LF_1LG---_0RG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_953_02 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RA_0RB1LE_0LF0LG_0RA---_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_953_03 : ~halts (TM_from_str "1RB---_1LB1RC_1RA1LD_1LE0LD_1RF0RG_1RG0RD_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_953_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LD0LC_1RE0RA_0RF1RF_1LA---_1RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
