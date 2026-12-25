(* RRBA7_772.v — 5 machine-checked BB(7) RRBA proofs (shard 772) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_772_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB1LD_0LE1RG_1RF0LC_0RA0RF_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_772_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_0RB0RD_1LA1RB_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_772_02 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_1LE0LD_1RA1LD_0RG0RF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_772_03 : ~halts (TM_from_str "1RB---_1LC0LB_0RC1RD_1RE1LB_0LD0RF_0RG1RA_1LE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_772_04 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1RB_1RE1RF_0LF---_1LA1LF_0RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
