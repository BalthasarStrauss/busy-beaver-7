(* RRBA7_152.v — 5 machine-checked BB(7) RRBA proofs (shard 152) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_152_00 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RA_1LE0LA_0LB1LB_1RC1RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_152_01 : ~halts (TM_from_str "1RB0LC_0RC1RB_0LD1RB_1LA1LE_0LD1LF_1LG1LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_152_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RF_0LD1RE_1LF1LA_0RB1RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_152_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1RB0LD_1LB1RA_0RE1RG_1LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_152_04 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LF_0RA0LG_0LC1RA_1LD---_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
