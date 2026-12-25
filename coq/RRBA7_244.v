(* RRBA7_244.v — 5 machine-checked BB(7) RRBA proofs (shard 244) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_244_00 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LA_0LE0LD_1RF1LE_1RG1RA_1LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_244_01 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RA_0RF1LE_0LE0LF_1LG1LA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_244_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1LD_1LA0LC_1RF1LB_1RG0RF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_244_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA0RB_1LE0RF_1RC0LC_1LE1LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_244_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
