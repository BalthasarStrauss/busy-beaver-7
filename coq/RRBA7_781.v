(* RRBA7_781.v — 5 machine-checked BB(7) RRBA proofs (shard 781) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_781_00 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0RE_1LB1LD_---0RF_0LA0RB_0RG0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_781_01 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RG_0LE0LD_1RF0RB_1RF1LG_1RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_781_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RC_1LE0LD_1RA1LE_1RF0RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_781_03 : ~halts (TM_from_str "1RB1LA_1LC1LD_0RA0LD_1LE1RC_0LB0LF_0LC1LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_781_04 : ~halts (TM_from_str "1RB0RC_0LC1RE_0RD1LB_1RA1RF_---1LC_0RD1RG_1RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
