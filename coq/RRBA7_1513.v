(* RRBA7_1513.v — 5 machine-checked BB(7) RRBA proofs (shard 1513) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1513_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE0RF_0LF0LG_0RB0RA_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1513_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LA1RD_0RE---_1RF0RA_1LA0LC_1LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1513_02 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LE1RC_1LG0LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1513_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1RF0LA_1RF1RB_1LC1LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1513_04 : ~halts (TM_from_str "1RB0RD_0LC0RC_1RE1LD_1LE0LA_0RF1RA_1RG1RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
