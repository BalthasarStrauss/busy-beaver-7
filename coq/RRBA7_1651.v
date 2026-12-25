(* RRBA7_1651.v — 5 machine-checked BB(7) RRBA proofs (shard 1651) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1651_00 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RB0RD_1LE1RC_1LA0LC_1LG0LB_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1651_01 : ~halts (TM_from_str "1RB1LC_0RC0RA_1RD0LF_1LE0RB_1LG1LF_0LD1RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1651_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_1LE0LB_0LA1LF_1RB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1651_03 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RG_0LA1LD_1RF0RF_0LC---_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1651_04 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_0RE0LB_---1RF_1LF1RA_1RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
