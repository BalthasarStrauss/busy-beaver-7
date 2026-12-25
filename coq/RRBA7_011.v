(* RRBA7_011.v — 5 machine-checked BB(7) RRBA proofs (shard 11) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_011_00 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1LE0LD_0RF0RG_0RC1RF_0LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_011_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LC0LD_1LE1LF_1LA1LG_1LD0RB_1RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_011_02 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_1LD1LE_0LF1RG_0LG0RB_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_011_03 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RD_1RE1RD_1LF1LG_1LC1LE_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_011_04 : ~halts (TM_from_str "1RB---_0RC0LE_1LB0RD_1LE1RD_1LF0LG_1LC1RG_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
