(* RRBA7_010.v — 5 machine-checked BB(7) RRBA proofs (shard 10) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_010_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1RB_1LF0LC_1RB0LC_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_010_01 : ~halts (TM_from_str "1RB---_0LC1LE_0RD1LB_1RE1RF_1LC0RC_0RD0RG_1RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_010_02 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RB0LF_0RC1LG_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_010_03 : ~halts (TM_from_str "1RB---_0LC1RD_1LF1LA_0RE0RB_1LC1LG_1RG0LE_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_010_04 : ~halts (TM_from_str "1RB---_0LC1RD_1RF0LD_0RE1LC_0LB0RA_1LD1RG_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
