(* SBC7_17459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17459_00 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RD_0LF1LB_0LF0LF_1LG0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LD_0RF1RB_0RF0RF_1RG0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17459_01 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RF_1LE0LD_0LA0LF_1LG0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LF_1RE0RD_0RA0RF_1RG0LA_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17459_02 : ~halts (TM_from_str "1RB---_1RC1LF_0LC1RD_1LE0RA_1LB1RE_0RD0LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RC1LD_1RE0LA_1RB1LE_0LD0RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17459_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LF_1LE1RC_0LB1LA_0LG0RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RF_1RE1LC_0RB1RA_0RG0LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17459_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RA_1LE0RE_0LB1LC_0LG0LC_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LA_1RE0LE_0RB1RC_0RG0RC_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17459_05 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_0LB1LE_0RE1LA_0LD1LB_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_0RB1RE_0LE1RA_0RD1RB_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17459_06 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RC1LE_1LC1LF_1LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LC1RE_1RC1RF_1RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17459_07 : ~halts (TM_from_str "1RB0LA_0LC---_1RF1LD_0LE0LG_1RC0RD_1LA0RE_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LF1RD_0RE0RG_1LC0LD_1RA0LE_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17459_08 : ~halts (TM_from_str "1RB0LA_0LC---_1RF1LD_0LE0LG_1RC1RC_1LA0RE_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LF1RD_0RE0RG_1LC1LC_1RA0LE_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17459_09 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LF0RD_0RE0LB_1LC1LG_1LA1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_0RF0LD_0LE0RB_1RC1RG_1RA1RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17459_10 : ~halts (TM_from_str "1RB0LA_0LC1LA_1RG1LD_1LE---_0LF0LG_0RC0RC_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RA_1LG1RD_1RE---_0RF0RG_0LC0LC_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17459_11 : ~halts (TM_from_str "1RB0LA_0RC1LC_1RD1RA_1LE0LG_0RA0LF_1LB1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1LD1LA_1RE0RG_0LA0RF_1RB1RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17459_12 : ~halts (TM_from_str "1RB0LA_0RC1LD_1RD1RE_1LE0LF_0RA0LB_0RD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1LD1LE_1RE0RF_0LA0RB_0LD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17459_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE---_0LF1LE_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0LA_1RE---_0RF1RE_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17459_14 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LA0RA_1LE1LG_0LF1LE_0RG0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RA0LA_1RE1RG_0RF1RE_0LG0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
