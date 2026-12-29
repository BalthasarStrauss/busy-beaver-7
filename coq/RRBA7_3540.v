(* RRBA7_3540.v — 5 machine-checked BB(7) RRBA proofs (shard 3540) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3540_00 : ~halts (TM_from_str "1RB1LA_0RC1LD_1RD1RE_0LA0RB_0RF0RG_1RA0RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3540_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RF0LD_1LE0LD_0LB0LG_1RB0RA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3540_02 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LA0RD_1RB0LB_0RF0LC_0RA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3540_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LB_0RF1RB_1LD1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3540_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1RE0RA_1LF0LC_0RD0LC_1LC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
