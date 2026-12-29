(* SBC7_1200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1200_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1RD_1LD0LB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1200_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1RD_1LD0LB_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1200_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1RD_1LD0LB_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1RB_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1LG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF0RG_0RA1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF0LG_0LA1LG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF1RG_0RA1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF1LG_0LA1RB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1200_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD0LC_1RB1LB_1RF1RG_0RA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD0RC_1LB1RB_1LF1LG_0LA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_1200_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_0LE0LB_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_1200_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_0LE0LB_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_1200_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1LE0LB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_1200_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1LE0LB_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=000111 d1a=0001 *)
Lemma sbc7_1200_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_1LG0LE_0RF0LB_1RA---_1RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;0;1;1;1] [0;0;1;0;0;1] [0;0;0;1] [0;1;1] 15000%N. Qed.
