(* RRBA7_728.v — 5 machine-checked BB(7) RRBA proofs (shard 728) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_728_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_1LE0RC_0LF---_1RG0LG_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_728_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LE0LG_1LF1RE_0RE1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_728_02 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD1RD_1LA0LE_1RF1LF_1LD1LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_728_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA1RG_1RA1RF_0RG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_728_04 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RC_0LA1LE_1LG1LF_1RA0LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
