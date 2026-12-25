(* RRBA7_047.v — 5 machine-checked BB(7) RRBA proofs (shard 47) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_047_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_1RF---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_047_01 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_1LE1LF_1RD---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_047_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RB0LD_0RE1LF_1RC---_0RA0LG_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_047_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_0RD1LA_0LF---_1RG0RG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_047_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LG1LD_1RE0LF_---1RD_0RA1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
