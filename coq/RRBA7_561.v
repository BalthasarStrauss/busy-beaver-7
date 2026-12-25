(* RRBA7_561.v — 5 machine-checked BB(7) RRBA proofs (shard 561) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_561_00 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RB_0LE0LF_1RA0LD_1RE1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_561_01 : ~halts (TM_from_str "1RB1RD_1RC0LG_0LA1RA_1RE---_0RF0LC_1LG1RE_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_561_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LD1RC_1RB0LE_1LB1LE_---1RG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_561_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_0LE---_1RF1LE_1RA1LF_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_561_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0RC_1RE0LA_1RA1RC_1LD0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
