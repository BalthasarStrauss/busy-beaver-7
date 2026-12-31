(* SBC7_11332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11332_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RE1LD_0LB0RC_0RA0RE_1LG1RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11332_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_---0RA_1LE1RB_1LF1LE_1RC1LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_---0LA_1RE1LB_1RF1RE_1LC1RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_11332_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_0RE---_1RF1RE_0RA0LE_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_11332_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_0RE---_1RF1RE_0RA1RF_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11332_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0RA_1LE0RF_1LB1LD_1LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0LA_1RE0LF_1RB1RD_1RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11332_05 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0RA_1LE0RF_1LB1LD_1RD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0LA_1RE0LF_1RB1RD_1LD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11332_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0RA_1LE1RB_1LB1LF_1LE---_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA0LA_1RE1LB_1RB1RF_1RE---_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11332_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RF0RA_1LE0RC_1LB1LD_0LB0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LF0LA_1RE0LC_1RB1RD_0RB0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11332_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RF0RA_1LE0RC_1LB1LD_0LB1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LF0LA_1RE0LC_1RB1RD_0RB1LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_11332_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RF0RA_1LE0RC_1LB1LD_1LG0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LF0LA_1RE0LC_1RB1RD_1RG0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_11332_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RF0RA_1LE0RC_1LB1LD_1LG1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_0LF0LA_1RE0LC_1RB1RD_1RG1LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11332_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF0RA_0RE1RD_1LE1LB_0RC---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF0LA_0LE1LD_1RE1RB_0LC---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11332_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF0RA_0RE1RD_1LE1LB_1RC---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF0LA_0LE1LD_1RE1RB_1LC---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11332_13 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1RA_1RE0LE_0RC1RF_0LD---_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_11332_14 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_0RE0LE_0RA0LF_1RB---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LA0RB_0LE0RE_0LA0RF_1LB---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
