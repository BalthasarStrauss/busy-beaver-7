(* RRBA7_057.v — 5 machine-checked BB(7) RRBA proofs (shard 57) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_057_00 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1LF_1RD1LE_---1RA_0RG0LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_057_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_1LB1LE_0RB0RF_---1RG_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_057_02 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0LE---_0RF1RE_0LF0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_057_03 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1RD_0LE0LF_1LG1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_057_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1RD0RB_0LE---_0RF1LA_1LF0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
