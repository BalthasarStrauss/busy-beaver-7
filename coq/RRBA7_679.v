(* RRBA7_679.v — 5 machine-checked BB(7) RRBA proofs (shard 679) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_679_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_1LE1RF_1RB1LE_1RF1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_679_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE1LF_1RA1LB_1LE1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_679_02 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1LA_0RF0RB_0LC1LF_0LG0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_679_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_1RG1RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_679_04 : ~halts (TM_from_str "1RB1LG_1LC1RA_---1LD_0RE0LD_1RA0RF_0LF1RE_0LB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
