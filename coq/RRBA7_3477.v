(* RRBA7_3477.v — 5 machine-checked BB(7) RRBA proofs (shard 3477) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3477_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA0LF_0LC1LA_0LG0RA_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3477_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_1RD1RA_0LE0RA_0LF1LE_0RC0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3477_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0RE0LF_0RF1RA_0RG1LA_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3477_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RE0LD_1RC0LB_1LC1RF_0RF1RG_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3477_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RC_1RC0LF_1RF1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
