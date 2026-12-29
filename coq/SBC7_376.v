(* SBC7_376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_376_00 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LC0LE_1LF1LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_376_01 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LC0LE_1LF1RF_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_376_02 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LC1LE_1LF1LE_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_376_03 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LE0LC_1LF1LE_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_376_04 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LE1LE_1LF1LE_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_376_05 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_0LB1RC_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_0RB1LC_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_376_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_0RG1RC_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_0LG1LC_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_376_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_1LD1RC_1LE0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_1RD1LC_1RE0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_376_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LB_1RE0LF_1LD1RC_1LE0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RB_1LE0RF_1RD1LC_1RE0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111001 d1a=- *)
Lemma sbc7_376_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LF_0LE1LF_0RA0LC_1RG0RC_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_376_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_1LE0LF_0LD0LA_1LG1LA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_1RE0RF_0RD0RA_1RG1RA_0LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_376_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_1LE0LF_0LD0LA_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_1RE0RF_0RD0RA_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_376_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_1LE0LG_0LD0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_1RE0RG_0RD0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_376_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0LE_1RA0LF_1LG0LC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_376_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RE_0LE0LF_1RA1RF_0LG0RA_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
