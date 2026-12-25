(* RRBA7_925.v — 5 machine-checked BB(7) RRBA proofs (shard 925) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_925_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_1LD0LE_1LC1RF_1LA---_1LG0LA_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_925_01 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LC_1RE1LD_0RF1RG_1LC0RE_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_925_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD1LD_1LA1RG_1RF0RB_1RA---_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_925_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RC_1LA1LE_0LF0LD_0LG0LA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_925_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RA_1RB1LE_1RA1RG_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
