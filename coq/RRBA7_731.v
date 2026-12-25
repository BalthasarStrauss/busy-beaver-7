(* RRBA7_731.v — 5 machine-checked BB(7) RRBA proofs (shard 731) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_731_00 : ~halts (TM_from_str "1RB1RA_0RC1RG_0RD1LF_1LD1LE_1RC0LE_0RA0LF_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_731_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1LD_0RB1RG_1RA0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_731_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LC1RD_1LA0LF_0RB1RG_0RD0LA_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_731_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE0LC_1RA1LB_1LG0RD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_731_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LC_1RA1LE_0RC1RF_0RG0RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
