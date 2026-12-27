(* RRBA7_2949.v — 5 machine-checked BB(7) RRBA proofs (shard 2949) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2949_00 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RG1LD_0LE---_0RF1LC_1LB0RF_1RF0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2949_01 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RA0LD_0RA1LE_0LG0LF_1RG0LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2949_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_---0LE_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2949_03 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RG_0RF---_0RD0RB_1RD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2949_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_---1LD_0LE0LG_1LF0RF_1RG1RD_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
