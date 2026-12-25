(* RRBA7_712.v — 5 machine-checked BB(7) RRBA proofs (shard 712) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_712_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG1LC_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_712_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0RG_0LG0LE_0LC0LF_0RB---_1LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_712_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_0LB0LA_1RB0RG_1LD---_1RB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_712_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD---_1LE1RF_1LF0LB_1RG0LB_0LB0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_712_04 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD0LB_1RE1RA_1LF---_0LA1LG_0RD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
