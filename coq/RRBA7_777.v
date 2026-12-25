(* RRBA7_777.v — 5 machine-checked BB(7) RRBA proofs (shard 777) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_777_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LD0RB_1RE0LD_1RF1RG_1LA1RD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_777_01 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LD_1LF1RF_0RB0RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_777_02 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_1LA0LF_1LG0RD_0LE---_0LB1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_777_03 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LF1LD_1LE0LC_1RB0LG_1RA1LB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_777_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0LF_1RA0LD_0RG1RC_0RB1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
