(* SBC7_17561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17561_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RA0LD_1LC1LE_0RA0LF_1LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1LA0RD_1RC1RE_0LA0RF_1RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17561_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_0RA0LD_1LE---_1RB0LG_0LA1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LF_0LA0RD_1RE---_1LB0RG_0RA1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17561_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1LE1LE_0LF0LB_0LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1RE1RE_0RF0RB_0RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17561_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RC_1LA1LE_1LF0LF_1LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LC_1RA1RE_1RF0RF_1RB1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17561_04 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0RA_1LB0LE_0LC0LF_1LG---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0LA_1RB0RE_0RC0RF_1RG---_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17561_05 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC1LD_1RF0LE_0LB1LG_1LE1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RC1RD_1LF0RE_0RB1RG_1RE1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17561_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1LE1LD_0LF0LG_0RA0LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1RE1RD_0RF0RG_0LA0RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17561_07 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LE0RD_1RC1LD_0LG1LF_1LB1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1RE0LD_1LC1RD_0RG1RF_1RB1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17561_08 : ~halts (TM_from_str "1RB0RB_0LC1LG_0LE0RD_1RE1LC_1LF1RA_1LD0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RG_0RE0LD_1LE1RC_1RF1LA_1RD0RF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17561_09 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RD_1LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LD_1RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17561_10 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA0RG_1LB0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA0LG_1RB0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17561_11 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17561_12 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LD0LC_0LE0LG_0LF1RA_1RG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RD0RC_0RE0RG_0RF1LA_1LG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17561_13 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LA1LE_0LD0LF_0LG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RA1RE_0RD0RF_0RG0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_17561_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1RA0LF_0LF0RE_1RD1LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_---0RD_1LA0RF_0RF0LE_1LD1RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.
