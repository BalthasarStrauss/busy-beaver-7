(* RRBA7_2410.v — 5 machine-checked BB(7) RRBA proofs (shard 2410) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2410_00 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RA_1LE1RD_1RC0LF_1LC1LF_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2410_01 : ~halts (TM_from_str "1RB---_0LC1RD_1RA1LA_1LE0RG_0RD1RF_0LF1LB_1LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2410_02 : ~halts (TM_from_str "1RB0LC_1LC1LB_0RD1LA_0RF1RE_1RA1RD_0RG1RE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2410_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1RA_---1LE_0RC1LA_0RG1LF_0RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2410_04 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LE0RD_0LA1LC_1LF1LE_1RA0LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
