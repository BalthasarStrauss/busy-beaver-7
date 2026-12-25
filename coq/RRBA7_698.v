(* RRBA7_698.v — 5 machine-checked BB(7) RRBA proofs (shard 698) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_698_00 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD0RG_1RF0LE_---1LC_1RB1RD_0RF0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_698_01 : ~halts (TM_from_str "1RB1LE_0LC1RG_---1LD_0RA0RD_1LF0RB_1RE1LB_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_698_02 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RD1LD_0LE1LF_1RA1LG_---0LC_1RE1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_698_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LD_---0RF_0LA1RG_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_698_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0RD_1LA1LF_0LF0LF_0LA0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
