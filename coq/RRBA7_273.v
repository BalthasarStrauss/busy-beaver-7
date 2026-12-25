(* RRBA7_273.v — 5 machine-checked BB(7) RRBA proofs (shard 273) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_273_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RA_1LE1RF_1LC0LE_1RC0RD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_273_01 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD---_1RE1LG_1LB0RE_1LD1RF_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_273_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD1RG_0LE---_1LA0RF_1LG1RB_0LB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_273_03 : ~halts (TM_from_str "1RB0RD_0RC1RG_1RD0LF_1RE0RA_1LE0LF_1LC0LF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_273_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RA0LD_1RE1LD_1RF0RA_---1RE_0RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
