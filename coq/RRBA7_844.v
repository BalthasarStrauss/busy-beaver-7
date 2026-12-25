(* RRBA7_844.v — 5 machine-checked BB(7) RRBA proofs (shard 844) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_844_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_844_01 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LE0LD_1LC0RF_0RA0LD_1RD1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_844_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD---_0LE1LE_1RA0RF_1LE0LC_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_844_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE0LG_1LF---_1LB1RA_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_844_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD1LC_1RE1LB_0RA0RE_---1RD_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
