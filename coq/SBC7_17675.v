(* SBC7_17675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17675_00 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17675_01 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0RC_1LE1RC_0LB---_1LG0LE_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0LC_1RE1LC_0RB---_1RG0RE_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17675_02 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD1RC_1LE1LG_0LB0RF_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD1LC_1RE1RG_0RB0LF_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17675_03 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD1RE_1LB0LD_0RB0RG_1LD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD1LE_1RB0RD_0LB0LG_1RD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17675_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LD0LE_1LA1LA_0LG1RC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RD0RE_1RA1RA_0RG1LC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_17675_05 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RF_1LE0LD_0LA1LG_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LF_1RE0RD_0RA1RG_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [1] [1;1;0] [1] [0;0;0;1;1;1] [0;0;1;1;1;1] [1;1;0;1;1;0] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_17675_06 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RF_1LE0LD_1LB1LG_0LF0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LF_1RE0RD_1RB1RG_0RF0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17675_07 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_0LE0LE_1LA1LC_0LG0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RG0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17675_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RB_1RA0LE_1LF1LC_---0LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LB_1LA0RE_1RF1RC_---0RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17675_09 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RC_0LF1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LC_0RF1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17675_10 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RC_1RD1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1LC_1LD1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17675_11 : ~halts (TM_from_str "1RB0LG_0LC0RB_0LA1RD_0RE---_1RF0RE_1LA0LC_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0RA1LD_0LE---_1LF0LE_1RA0RC_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17675_12 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RF1LD_1LE1LE_1LA1LG_0RA---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_1LF1RD_1RE1RE_1RA1RG_0LA---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17675_13 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RF0LD_0LE---_1LA0RC_1RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LC_0LF0RD_0RE---_1RA0LC_1LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17675_14 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_0RE---_1LD1RF_1LG0RB_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_0LE---_1RD1LF_1RG0LB_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
