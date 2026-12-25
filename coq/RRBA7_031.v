(* RRBA7_031.v — 5 machine-checked BB(7) RRBA proofs (shard 31) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_031_00 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0RE_0LE0RB_1RA1LF_1LC1LG_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_031_01 : ~halts (TM_from_str "1RB---_1RC1RE_1LC0LD_0LE1LD_0LF0RB_0RG0RA_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_031_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LC0LD_1LF1LE_1LD0RG_0RB1LA_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_031_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RB_1LA0LC_0RF1RA_0LF0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_031_04 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RG_1LB0LE_1LF0LE_1RF0LG_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
