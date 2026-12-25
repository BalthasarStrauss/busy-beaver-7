(* RRBA7_855.v — 5 machine-checked BB(7) RRBA proofs (shard 855) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_855_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LA1RD_1RD---_1LG0LA_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_855_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RA_1LE1RF_1LC0LE_1RC0RD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_855_02 : ~halts (TM_from_str "1RB1LC_1LA1LA_1LD0LB_1RD0LE_---0RF_0RG1RG_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_855_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RF_1LE1RB_1LB0LE_0LB0RG_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_855_04 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD---_1LC0LE_1RA1LF_1LE1LG_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
