(* RRBA7_1143.v — 5 machine-checked BB(7) RRBA proofs (shard 1143) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1143_00 : ~halts (TM_from_str "1RB1LC_0LA1LF_0RC1RD_1RE0RA_1LB0RA_1LG1LE_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1143_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_1RF0RG_1LE0RG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1143_02 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LF_1RA1LE_1LG0LD_1LF1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1143_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RD1LA_0RA1LD_1RD1RF_1RG1RC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1143_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LF_1RA0RD_1LF1RB_0RD0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
