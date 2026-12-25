(* RRBA7_918.v — 5 machine-checked BB(7) RRBA proofs (shard 918) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_918_00 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LA0LG_0RF1RE_1LD0RE_0LC1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_918_01 : ~halts (TM_from_str "1RB1RA_0LC0LA_0RA1LD_1LE0LF_1LA1LD_0LG1RC_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_918_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1LB_1RA0LE_1LC1RC_---0RG_1LD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_918_03 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LB_0RE1RB_1RF0RD_0LC1RA_1LC1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_918_04 : ~halts (TM_from_str "1RB0RB_1RC0RG_0LD1RC_1LE1LD_0RF0RA_---1RB_1RF1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
