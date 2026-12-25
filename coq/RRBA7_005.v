(* RRBA7_005.v — 5 machine-checked BB(7) RRBA proofs (shard 5) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_005_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LE_1RE0RF_1LC0RD_1RG0LG_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_005_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1RD_0LE0RE_1RF0LG_1RG0RA_1LE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_005_02 : ~halts (TM_from_str "1RB---_1RC0RG_0LC0LD_1LA1LE_0LF1LE_0RF1LD_1RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_005_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_1LF0RD_1RE0RD_0RC0LA_1LA1LD_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_005_04 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RC0RD_0RD0RE_1LF1RE_1LG1LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
