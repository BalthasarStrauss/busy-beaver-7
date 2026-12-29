(* SBC7_6964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6964_00 : ~halts (TM_from_str "1RB1LA_0RC0RC_0RD1RG_1RE0LE_0LF0RA_1LD1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6964_01 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD0RG_1LE---_0LF0LB_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD0LG_1RE---_0RF0RB_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6964_02 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD0RG_1LE---_0LF0LB_1LB0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD0LG_1RE---_0RF0RB_1RB0RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6964_03 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD0RG_1LE---_0LF1LD_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD0LG_1RE---_0RF1RD_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6964_04 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD0RG_1LE---_0LF1LD_1LB0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD0LG_1RE---_0RF1RD_1RB0RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6964_05 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE0LG_---0LF_1LG1LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE0RG_---0RF_1RG1RC_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6964_06 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE0LG_---0LF_1LG1LC_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE0RG_---0RF_1RG1RC_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11011 *)
Lemma sbc7_6964_07 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE0LG_---1RF_1LG1LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE0RG_---1LF_1RG1RC_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6964_08 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE1LG_0LF0LD_1LB---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE1RG_0RF0RD_1RB---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6964_09 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_0LE1LG_0LF0LD_1RA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_0RE1RG_0RF0RD_1LA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6964_10 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_1LE0LF_---0RD_1RG0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_1RE0RF_---0LD_1LG0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110010 d1a=11001 *)
Lemma sbc7_6964_11 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_1LE0LF_---1RD_1RG0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_1RE0RF_---1LD_1LG0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6964_12 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_1LE1LF_1RD0LD_1LG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_1RE1RF_1LD0RD_1RG0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6964_13 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_1LE1LF_1RD0LD_1LG1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_1RE1RF_1LD0RD_1RG1RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6964_14 : ~halts (TM_from_str "1RB1LA_0RC0RC_1LD1RA_1LE1LF_1RD0LD_1LG1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LC_1RD1LA_1RE1RF_1LD0RD_1RG1RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
