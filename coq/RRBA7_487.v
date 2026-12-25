(* RRBA7_487.v — 5 machine-checked BB(7) RRBA proofs (shard 487) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_487_00 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_487_01 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RC1RE_1RF0RC_1RG1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_487_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RF0LD_1RA1LA_0RC1RF_0LB0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_487_03 : ~halts (TM_from_str "1RB1RA_0LC0LE_1RE0LD_1LC1RG_---1LF_0LE1RG_0RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_487_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0LG_1RE1RD_1LA0RC_1LG0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
