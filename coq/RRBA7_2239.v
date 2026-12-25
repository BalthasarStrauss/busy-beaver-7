(* RRBA7_2239.v — 5 machine-checked BB(7) RRBA proofs (shard 2239) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2239_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LC0LA_1LE1RB_0RG1RA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2239_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1RE---_1RF1LE_1RA1RG_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2239_02 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RB_0LD1LE_0LF0LA_1RF0RG_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2239_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RA_0LE0LD_1RF1LB_0RC0RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2239_04 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD---_1RD1LE_1LG0RB_0RE0LC_0LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
