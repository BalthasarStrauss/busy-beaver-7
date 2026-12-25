(* RRBA7_706.v — 5 machine-checked BB(7) RRBA proofs (shard 706) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_706_00 : ~halts (TM_from_str "1RB1LC_0LA0RB_1RD0LC_1LA1RE_0RB0RF_1RG0RE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_706_01 : ~halts (TM_from_str "1RB---_0LC1RA_1RE1LD_1LC0LC_1RF0RE_1LD1RG_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_706_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_0RD1RE_0LE1RD_1LF0RA_0RC0LG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_706_03 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LF0LD_0RD1LE_1RB0LC_1RD0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_706_04 : ~halts (TM_from_str "1RB0RA_1RC1LD_1LD0RA_1RF0LE_0LG1LC_---1RD_0LD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
