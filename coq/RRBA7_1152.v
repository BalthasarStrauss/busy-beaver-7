(* RRBA7_1152.v — 5 machine-checked BB(7) RRBA proofs (shard 1152) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1152_00 : ~halts (TM_from_str "1RB0RC_0LC1LF_0RA1RD_0LE0RG_0LF0RD_1LB1RC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1152_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LA0LD_1LB0LD_0LC0RF_1RA1RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1152_02 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0LD_1LE0LB_0LF1RA_1LC0RG_1RF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1152_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LG_1LE0LD_1RF1LD_1RA0RF_0LF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1152_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LD1RE_1RG1LE_1LA0LE_1RA0RB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
