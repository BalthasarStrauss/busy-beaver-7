(* RRBA7_026.v — 5 machine-checked BB(7) RRBA proofs (shard 26) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_026_00 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_0RC0LC_1RF1LE_1RG0RF_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_026_01 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0RE1LG_0RB0RF_1RB1RA_0LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_026_02 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_0LE0LE_0RA0LG_1RA1RE_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_026_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE0LG_0RD0RA_1RA1RE_1RD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_026_04 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RG_1RE1LD_1LB1RF_1RE0LC_0RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
