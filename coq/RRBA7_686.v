(* RRBA7_686.v — 5 machine-checked BB(7) RRBA proofs (shard 686) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_686_00 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_0LE1LB_1LG1RF_1LE1RE_0RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_686_01 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RE0RD_1LA1RF_1RD0RD_1RG0RC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_686_02 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0LC_0RA0LA_1RF1RB_0RG0LG_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_686_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA---_0LE1LD_1RF0LA_0RG0RF_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_686_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RE_0LA0RA_1RF1RG_0RD0LB_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
