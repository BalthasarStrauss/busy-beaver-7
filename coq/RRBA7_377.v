(* RRBA7_377.v — 5 machine-checked BB(7) RRBA proofs (shard 377) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_377_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0LE1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_377_01 : ~halts (TM_from_str "1RB1RE_0LC0RB_1LA1LD_1LC0LD_1RF0RE_1RD1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_377_02 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1RF_1LA1RE_1RG1LB_1RC---_1RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_377_03 : ~halts (TM_from_str "1RB0RD_1LC---_1RD1LC_1RE1RA_1RF0RG_1LG1RE_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_377_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD1RF_1LE0LD_0RG1LB_---1RG_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
