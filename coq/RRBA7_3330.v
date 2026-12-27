(* RRBA7_3330.v — 5 machine-checked BB(7) RRBA proofs (shard 3330) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3330_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3330_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA0LF_0RC0RG_1LC1LB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3330_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1RF0LE_0RG0LD_1RG---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3330_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RF_0RA1LD_---0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3330_04 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LG_1RE0LD_1LF1RC_1RG1LF_0LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
