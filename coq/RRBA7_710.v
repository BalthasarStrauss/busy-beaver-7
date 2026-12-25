(* RRBA7_710.v — 5 machine-checked BB(7) RRBA proofs (shard 710) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_710_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA---_1RA0RF_1RG1RE_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_710_01 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1RB_1LD1RE_0RF1LE_---1LG_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_710_02 : ~halts (TM_from_str "1RB0RG_1LC1RC_---1RD_1LE0RD_0LE0LF_1RG1LF_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_710_03 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LC_0RA0LF_0LC1RG_0RE0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_710_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG1RD_0LF1LE_1LD0LE_0RC---_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
