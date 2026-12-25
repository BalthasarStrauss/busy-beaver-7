(* RRBA7_021.v — 5 machine-checked BB(7) RRBA proofs (shard 21) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_021_00 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LA_0RE0RG_0RF1RE_1LG0RD_0LB1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_021_01 : ~halts (TM_from_str "1RB---_0LC0RG_0RA1RD_1RE0RB_0LF0LF_0LC1LF_1RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_021_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE1RD_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_021_03 : ~halts (TM_from_str "1RB---_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_021_04 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_0RE0RC_1LA0LG_1LG0RB_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
