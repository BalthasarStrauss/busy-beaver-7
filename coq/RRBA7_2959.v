(* RRBA7_2959.v — 5 machine-checked BB(7) RRBA proofs (shard 2959) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2959_00 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD0RA_1LE0LF_1RC1LA_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2959_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE1LD_1LE---_1RF1LF_0RB0LF_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2959_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0RF_1RE1LB_0RA0LD_0LF0RC_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2959_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1RE1LC_1RF0RE_0LG1LF_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2959_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LC_1RE1LC_1RA0RE_0RG1LA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
