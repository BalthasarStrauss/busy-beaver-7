(* RRBA7_3408.v — 5 machine-checked BB(7) RRBA proofs (shard 3408) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3408_00 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RB_0LE---_1RA1LF_0LG0RA_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3408_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LC1LD_1RA0LD_0RC0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3408_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LD_1LE---_1LF0LG_1LG1LA_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3408_03 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD---_1LE0LF_1RA0RF_1LD1LG_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3408_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD0RE_0RF1LC_1LF0LB_0LA---_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
