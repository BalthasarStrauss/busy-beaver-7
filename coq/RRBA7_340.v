(* RRBA7_340.v — 5 machine-checked BB(7) RRBA proofs (shard 340) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_340_00 : ~halts (TM_from_str "1RB0RG_0LC0LB_---1LD_0RE0LD_0LF1RF_1RG1LF_1LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_340_01 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_340_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE1RE_1LA0RG_1RA0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_340_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RB1LD_1LE0LF_0RB1LG_0RF0LC_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_340_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0RG_1RF0RB_1RA---_0LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
