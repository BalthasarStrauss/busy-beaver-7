(* RRBA7_054.v — 5 machine-checked BB(7) RRBA proofs (shard 54) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_054_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1LB1RF_1RA0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_054_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RF0LD_0RD1LA_1RB1RG_0RB1RE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_054_02 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_0LE1LG_0RE0RB_0RB0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_054_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD0LF_1RE0RD_1LC0RD_1LG---_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_054_04 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD1RF_---1LE_0LG1LB_0RG1RG_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
