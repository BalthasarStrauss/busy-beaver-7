(* RRBA7_2957.v — 5 machine-checked BB(7) RRBA proofs (shard 2957) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2957_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD1LC_1RE0RA_1RA0LF_0RE1LF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2957_01 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RG_1LE1LD_0RF1LA_1RC0RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2957_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RG1LE_0RA0LC_0LD0LG_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2957_03 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LC_1LE0RC_1LF0LE_1RB1LE_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2957_04 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RB_1LE0LD_1RF1LD_1RA0RF_1RC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
