(* SBC7_17766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17766_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_1LE1LA_1RB1LG_0RE0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_1RE1RA_1LB1RG_0LE0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17766_01 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RA_0RA0LE_0LD0LF_1LG0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LA_0LA0RE_0RD0RF_1RG0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17766_02 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LA_1LE1LD_1RF1LB_1RA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0RA_1RE1RD_1LF1RB_1LA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D B [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17766_03 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_0RA0LE_0LD0LF_0LB0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_0LA0RE_0RD0RF_0RB0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17766_04 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0RE_---0LE_0LF0RA_1LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD0LE_---0RE_0RF0LA_1RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17766_05 : ~halts (TM_from_str "1RB0LB_1RC1LG_1LD1LF_0LA0LE_0RA0LC_0LE0RF_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RG_1RD1RF_0RA0RE_0LA0RC_0RE0LF_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17766_06 : ~halts (TM_from_str "1RB0LC_0LA0LB_1LD1LE_0RE0RF_1LB1RF_1RD0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RB_1RD1RE_0LE0LF_1RB1LF_1LD0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17766_07 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_0RE1LD_1RF1LA_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_0LE1RD_1LF1RA_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17766_08 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0RG_1LE1RA_1RF0LE_1LB---_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_1LD0LG_1RE1LA_1LF0RE_1RB---_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17766_09 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LF_1LA0LG_1RF0RE_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RF_1RA0RG_1LF0LE_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17766_10 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LB_---0RF_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RB_---0LF_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17766_11 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LD_1LA0LB_0RF0LB_1RD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD0RD_1RA0RB_0LF0RB_1LD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17766_12 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA1LB_0LE0RF_1RD1RE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA1RB_0RE0LF_1LD1LE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17766_13 : ~halts (TM_from_str "1RB0LC_0LC0RE_1LD0LC_1LE1LG_1RF1LA_1RD1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LE_1RD0RC_1RE1RG_1LF1RA_1LD1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17766_14 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LG1RD_1LE1LF_1LA0LF_0LE0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_1RG1LD_1RE1RF_1RA0RF_0RE0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
