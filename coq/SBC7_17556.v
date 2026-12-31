(* SBC7_17556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17556_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE---_1LF0RC_0RG0LB_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE---_1RF0LC_0LG0RB_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17556_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD0LC_1RE1LA_0LE1RF_0RA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD0RC_1LE1RA_0RE1LF_0LA---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17556_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_1LF1LG_0RG0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_1RF1RG_0LG0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17556_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA0LF_0LF1LD_---0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA0RF_0RF1RD_---0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17556_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RF0LD_1LA---_0LF1LG_1RB0RF_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LF0RD_1RA---_0RF1RG_1LB0LF_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17556_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LD0LC_1RB0LA_0LF0RE_1LE0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1RD0RC_1LB0RA_0RF0LE_1RE0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17556_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RA0LD_1LE---_1RB1LC_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LA0RD_1RE---_1LB1RC_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17556_07 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RA0LD_1LE1LA_0LC1LC_0LF0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LA0RD_1RE1RA_0RC1RC_0RF0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17556_08 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RG_1LE0LD_0LF0LA_1RB0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LG_1RE0RD_0RF0RA_1LB0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17556_09 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1LE0LD_0LA0LA_1RE0RB_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1RE0RD_0RA0RA_1LE0LB_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17556_10 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RG_1RC0LE_0RA1LF_0LA0RD_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LG_1LC0RE_0LA1RF_0RA0LD_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17556_11 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1RA_---1LE_0LG1LF_1LB0LD_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1LA_---1RE_0RG1RF_1RB0RD_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17556_12 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RA_0LA1LE_0RF0LB_0LA1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD1LA_0RA1RE_0LF0RB_0RA1RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E F [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17556_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_---0LE_1LA1RF_1LB0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_---0RE_1RA1LF_1RB0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17556_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1LD_1LA1LE_1LA---_0RA0LF_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RC1RD_1RA1RE_1RA---_0LA0RF_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
