(* SBC7_17395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17395_00 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_0LE0LA_1LF0RC_1LG1RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_0RE0RA_1RF0LC_1RG1LE_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17395_01 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LA1LC_0RE1RD_0RA1RF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RA1RC_0LE1LD_0LA1LF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17395_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LA0LD_0RE---_1LC0RG_1LD1RE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RA0RD_0LE---_1RC0LG_1RD1LE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17395_03 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LF1LD_1LE---_1LA1LB_1RG1LF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RF1RD_1RE---_1RA1RB_1LG1RF_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17395_04 : ~halts (TM_from_str "1RB0LB_0LC1LA_0LG0RD_0RE---_1RF1RA_1LB1RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_0RG0LD_0LE---_1LF1LA_1RB1LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_17395_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0RG0RF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0LG0LF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17395_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RF_1LB---_0LA0LG_1RB0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LF_1RB---_0RA0RG_1LB0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17395_07 : ~halts (TM_from_str "1RB0LB_0RC1RE_1LD0RB_0LE---_0LF0LD_0RG1LA_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LE_1RD0LB_0RE---_0RF0RD_0LG1RA_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17395_08 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LG1LD_1RE1RE_1LF0RF_1RD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1RG1RD_1LE1LE_1RF0LF_1LD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_17395_09 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF0RD_1RE1LG_1RC0LA_0LD---_1RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LF0LD_1LE1RG_1LC0RA_0RD---_1LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_17395_10 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA0RF_0LF0LA_1RE0RG_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RE1RD_0LA0LF_0RF0RA_1LE0LG_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17395_11 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RD1RD_1LF1RE_0RD1LA_0LG1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RF_1LD1LD_1RF1LE_0LD1RA_0RG1LE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17395_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC0LF_1RB1LA_0LA1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RC0RF_1LB1RA_0RA1RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17395_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0LB_0LE0LA_1RD0RF_1RB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD0RB_0RE0RA_1LD0LF_1LB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17395_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LF_1RB1RA_0LB0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RF_1LB1LA_0RB0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
