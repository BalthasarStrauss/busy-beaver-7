(* RRBA7_146.v — 5 machine-checked BB(7) RRBA proofs (shard 146) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_146_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB1RF_1RG0RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_146_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_1RF1RB_1LC---_1RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_146_02 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RC_0LA0RG_1LF1LF_0LA0LE_0RF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_146_03 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE1LD_1LB0LF_0LF---_1RG0LD_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_146_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LC_0RF---_1RF0RG_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
