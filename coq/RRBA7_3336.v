(* RRBA7_3336.v — 5 machine-checked BB(7) RRBA proofs (shard 3336) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3336_00 : ~halts (TM_from_str "1RB1LF_0LC0RD_1RF1LA_1RE0LG_0RB0RD_0LG---_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3336_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_---1RD_1RE1LA_0RF0RD_1LG0LD_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3336_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_0LC0RD_1LE1RG_0LF---_1LG1LD_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3336_03 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LD0LC_0LE0LA_1LF0RF_1RB---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3336_04 : ~halts (TM_from_str "1RB1RA_0LC0RC_0RA0LD_1LE0RF_1LC0LD_1RD1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
