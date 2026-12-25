(* RRBA7_727.v — 5 machine-checked BB(7) RRBA proofs (shard 727) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_727_00 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1RG_0RE1RB_1LF1RD_0LB0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_727_01 : ~halts (TM_from_str "1RB1RE_0LC1RG_0RE1RD_1LE0LA_0RA0LF_0LD0RC_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_727_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1RE0LD_0LF1LA_1RA1LF_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_727_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0LB_1LE1RA_0LF1LC_0RF1LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_727_04 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LD1RC_1RE1LB_0RF0RE_1LF1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
