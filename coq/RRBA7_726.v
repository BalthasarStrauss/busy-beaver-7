(* RRBA7_726.v — 5 machine-checked BB(7) RRBA proofs (shard 726) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_726_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE1RF_1RD1LE_1RA0RD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_726_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1RF_1RB0RG_1RD0RB_---0LA_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_726_02 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD---_1RE0RB_0LG1RF_1RD0RE_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_726_03 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LA1LD_1LE1LF_0RA---_1RG0LC_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_726_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LD0RB_1RG0LE_1RD1RF_0LD---_1LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
