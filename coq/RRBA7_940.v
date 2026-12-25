(* RRBA7_940.v — 5 machine-checked BB(7) RRBA proofs (shard 940) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_940_00 : ~halts (TM_from_str "1RB0LC_0LA0RG_1LD1RE_0LE1LC_0RF1RB_1RD0RE_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_940_01 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_0LC0RA_1LB0RF_0LF1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_940_02 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RA_0LE0LD_1LA1LF_0RD1LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_940_03 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LG0LE_0RA1LF_1LB0LD_1LE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_940_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_1LE1RF_---0RD_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
