(* SBC7_17598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LA0LF_0LG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RA0RF_0RG---_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_1LG0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_1RG0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF0RE_0LD0LD_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RF0LE_0RD0RD_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1LE_1LF0RE_0LC0RE_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1RE_1RF0LE_0RC0LE_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17598_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LC0LE_0RA1LG_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RC0RE_0LA1RG_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17598_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LC0LE_0RF1LG_1RB1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RC0RE_0LF1RG_1LB1LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17598_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_1LE1LB_0LG0LF_0LA1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_1RE1RB_0RG0RF_0RA1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_17598_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LF_0RA0LE_1LB0LE_1RD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0RF_0LA0RE_1RB0RE_1LD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17598_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LE0RA_1LA0RC_1RG---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RE0LA_1RA0LC_1LG---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17598_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LF_1LG1RE_1LC1LF_0LC0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0RF_1RG1LE_1RC1RF_0RC0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RB_1LE1LB_0LC0LF_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LB_1RE1RB_0RC0RF_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RB_1LE1LB_0LF0LF_0LA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LB_1RE1RB_0RF0RF_0RA1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17598_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LF_0LC1RE_1LE0LA_0LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RF_0RC1LE_1RE0RA_0RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17598_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_1LA0RB_1LF1LE_1RC---_0RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RB_1RA0LB_1RF1RE_1LC---_0LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17598_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LE1LB_0LC1LF_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RE1RB_0RC1RF_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
