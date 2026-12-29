(* RRBA7_3421.v — 5 machine-checked BB(7) RRBA proofs (shard 3421) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3421_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_1LE1RC_0LB0LF_0LC0LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3421_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0LC_0LE0LF_1LF0RG_1RB---_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3421_02 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0RA_1RC1LE_0RE1LD_0RC1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3421_03 : ~halts (TM_from_str "1RB1LC_0LA1LG_1RD0LG_1LG0RE_0RF1RF_0RC---_1RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3421_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0RE0LF_1RB1RA_1LA1LG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
