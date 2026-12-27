(* RRBA7_3328.v — 5 machine-checked BB(7) RRBA proofs (shard 3328) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3328_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LE1LD_1LA1RG_1RF0LD_0RB0RE_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3328_01 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LB_0RA0LD_0RF---_1RG0RD_1RB1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3328_02 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0RC0LE_0LF1LG_0RG0LC_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3328_03 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD1LG_1LE0RB_0LC0LF_1RA1LE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3328_04 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1RA_0LE0LD_1RF1LD_0RC0RF_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
