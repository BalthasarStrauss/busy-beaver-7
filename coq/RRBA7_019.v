(* RRBA7_019.v — 5 machine-checked BB(7) RRBA proofs (shard 19) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_019_00 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1RE0LC_1RG1RD_1RE0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_019_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0LD_1RE0LE_1LF0LC_1RG1RD_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_019_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LC_1RE1RG_0RB0RF_0RA1RD_1LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_019_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RA_1RB1LE_1RE1RG_0RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_019_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE0LE_0LF0RF_0RG0RG_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
