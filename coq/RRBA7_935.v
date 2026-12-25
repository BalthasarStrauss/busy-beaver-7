(* RRBA7_935.v — 5 machine-checked BB(7) RRBA proofs (shard 935) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_935_00 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RD0LB_0RF1RE_1RD0LC_1RG---_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_935_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD1LC_1RE1RA_1RF0RB_1LB1RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_935_02 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_0LE0LF_1RA0LD_1RE0RD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_935_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE1RD_0RG0RB_1RD0LF_1RE0LB_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_935_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD0LC_1LE1RG_1RA---_1RE0RB_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
