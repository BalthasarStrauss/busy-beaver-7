(* SBC7_17495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17495_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RF0LD_0LE---_1LA0RC_1RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_0LF0RD_0RE---_1RA0LC_1LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17495_01 : ~halts (TM_from_str "1RB0LG_0LC1RF_---1LD_0LE1LG_1RD0RA_1RA0LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_---1RD_0RE1RG_1LD0LA_1LA0RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17495_02 : ~halts (TM_from_str "1RB0LG_0LC1RG_0RE1LD_1LE---_1RF1RA_1LB0RF_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LG_0LE1RD_1RE---_1LF1LA_1RB0LF_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17495_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LF_1LE0RE_1LF0LA_1RE0LE_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0RF_1RE0LE_1RF0RA_1LE0RE_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17495_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_0RE0RC_1LF0LB_0LA0LF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_0LE0LC_1RF0RB_0RA0RF_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17495_05 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1LD_1RE---_1LF0RC_1LB0LF_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1RD_1LE---_1RF0LC_1RB0RF_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17495_06 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LB0LD_1RE---_0RF1RG_1LG0RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RB0RD_1LE---_0LF1LG_1RG0LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17495_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE---_1LA0RF_0LC0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD0RA_1RE---_1RA0LF_0RC0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17495_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD---_1LE1RB_0LF0LE_1RB1LA_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD---_1RE1LB_0RF0RE_1LB1RA_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17495_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE1LF_1RD1RC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE1RF_1LD1LC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17495_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RC_0RC1LE_0LD1LA_---0RC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LC_0LC1RE_0RD1RA_---0LC_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17495_11 : ~halts (TM_from_str "1RB0LG_0RC1LA_0RD0LB_1LE1RB_1LF0RF_0LB1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_0LD0RB_1RE1LB_1RF0LF_0RB1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17495_12 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RB_0LE---_1RC1RF_0LB1RB_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD1LB_0RE---_1LC1LF_0RB1LB_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17495_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RB_0LE1RB_---0LF_1RC1RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD1LB_0RE1LB_---0RF_1LC1LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17495_14 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LA1RA_---0LE_0LA0LF_1RA1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RD_1RA1LA_---0RE_0RA0RF_1LA1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A B G [1] [0] [0;1;1] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
