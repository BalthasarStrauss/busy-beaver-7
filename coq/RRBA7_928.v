(* RRBA7_928.v — 5 machine-checked BB(7) RRBA proofs (shard 928) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_928_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD1LC_1RF1RE_1RF0RD_1LA0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_928_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1RA0RA_0RF0LF_1RD0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_928_02 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD0LA_1RB1RE_---1LF_1LG0LF_1LD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_928_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LG_1LC0LD_0RE0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_928_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LA_0LD0RB_0RF0LC_1RA0RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
