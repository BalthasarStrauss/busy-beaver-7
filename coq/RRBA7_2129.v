(* RRBA7_2129.v — 5 machine-checked BB(7) RRBA proofs (shard 2129) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2129_00 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LC0LD_0RA1LE_1LD0LE_1RG0LD_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2129_01 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RD_1LE1LA_1LG1LF_0LD---_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2129_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD1LG_1RE---_1LA1RE_1LE0LG_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2129_03 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1RD_1LE0LC_1RB0LF_1LD1LA_1RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2129_04 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_0RD---_0LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
