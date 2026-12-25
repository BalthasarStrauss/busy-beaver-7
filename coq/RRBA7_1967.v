(* RRBA7_1967.v — 5 machine-checked BB(7) RRBA proofs (shard 1967) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1967_00 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LG1RD_0RE---_1LF0LG_1RA0RF_0RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1967_01 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RA_1RE1LD_1LF1RC_1LD0LF_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1967_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LD_1LA0RG_0RB1LA_0LA0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1967_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_1RA0RF_1RD1RE_0RG0LF_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1967_04 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1RD0RB_1RF1LD_1LE1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
