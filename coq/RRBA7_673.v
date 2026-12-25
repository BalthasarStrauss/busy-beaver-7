(* RRBA7_673.v — 5 machine-checked BB(7) RRBA proofs (shard 673) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_673_00 : ~halts (TM_from_str "1RB---_1LC1RG_1RA0RD_1LF1RE_1RD0RA_0LC0LF_1RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_673_01 : ~halts (TM_from_str "1RB1RD_0RC0LC_0LD1RA_1LE---_1LF0LE_0RG0LG_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_673_02 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RF_1RA0LE_---1LC_0RG0LC_1RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_673_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_1LG1LB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_673_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1LE_1LC0LG_1RC0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
