(* RRBA7_832.v — 5 machine-checked BB(7) RRBA proofs (shard 832) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_832_00 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LE1LD_1LB0LF_0RD---_1LG0LD_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_832_01 : ~halts (TM_from_str "1RB0RG_0LC1LA_1RD1LC_---0LE_1RG1LF_0RD0LB_1RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_832_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_0RC1LF_1RA---_0RE0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_832_03 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RD_1RA0LE_0RD1LF_0LB1LC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_832_04 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC1LF_1RF---_0RC1RG_0RA1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
