(* RRBA7_1962.v — 5 machine-checked BB(7) RRBA proofs (shard 1962) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1962_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0LF_1RE1LF_1LF---_1LA0LD_0RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1962_01 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF1RG_1RF0RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1962_02 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_1LE1LG_0LF---_1RA0RF_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1962_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LD0RB_1RE0LD_1RF0RG_1RA0RE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1962_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0LD_0RE1LG_1RF---_1RA0RB_1LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
