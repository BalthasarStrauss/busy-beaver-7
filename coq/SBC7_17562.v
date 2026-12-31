(* SBC7_17562.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17562) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17562_00 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF1LD_1LE0LG_1RA0LC_0LD0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF1RD_1RE0RG_1LA0RC_0RD0LB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17562_01 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0RG_0RB1LE_1RF0LB_0LA0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_1RD0LG_0LB1RE_1LF0RB_0RA0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17562_02 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1LB_0LB1RG_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1RB_0RB1LG_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17562_03 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17562_04 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17562_05 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1LC_0LC1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1RC_0RC1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17562_06 : ~halts (TM_from_str "1RB0RC_0LA0LA_1RD0LB_1LE0RG_1LC0LF_0LE---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RA_1LD0RB_1RE0LG_1RC0RF_0RE---_0LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17562_07 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LD_1LE0RA_0LA0LF_1LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RD_1RE0LA_0RA0RF_1RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17562_08 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0LD_1LE0RA_0LG0LF_1LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0RD_1RE0LA_0RG0RF_1RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17562_09 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD1RB_1LE1RG_1LB0LF_0LE---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD1LB_1RE1LG_1RB0RF_0RE---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17562_10 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD0RC_1LE0RG_1LG1LF_1LB---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD0LC_1RE0LG_1RG1RF_1RB---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17562_11 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0LG_1LB0RA_1RF0LF_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0RG_1RB0LA_1LF0RF_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17562_12 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_1LB0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_1RB0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_17562_13 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LG_0RE0RA_1RF0LF_1LG---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RG_0LE0LA_1LF0RF_1RG---_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E D [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17562_14 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_0RE1RD_1LE1LB_1LG0LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_0LE1LD_1RE1RB_1RG0RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
