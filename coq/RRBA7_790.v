(* RRBA7_790.v — 5 machine-checked BB(7) RRBA proofs (shard 790) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_790_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LF0LD_0RE1LB_1RC1LA_1RD0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_790_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0RD_---1RE_1LB0LG_1LE0RA_0LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_790_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RE_1LB---_1LF0RF_0RC1LG_1RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_790_03 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RF_1RA0LE_---1LC_0RG0LC_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_790_04 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LA0LC_0RC---_1RG0LD_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
