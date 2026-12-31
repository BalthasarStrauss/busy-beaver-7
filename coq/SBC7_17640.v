(* SBC7_17640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17640_00 : ~halts (TM_from_str "1RB0LA_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17640_01 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RG_1LF0LG_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LG_1RF0RG_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17640_02 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_0LC1LE_0RF0RD_1RB1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_0RC1RE_0LF0LD_1LB1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17640_03 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_0LE0LC_1LF0RC_1RE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LA0RD_0RE0RC_1RF0LC_1LE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17640_04 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LG_1LE1LD_1RB0LC_---0RA_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RG_1RE1RD_1LB0RC_---0LA_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17640_05 : ~halts (TM_from_str "1RB0LB_0LC---_1LE1RD_1LA0RG_1LF0LA_0RC0RC_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RE1LD_1RA0LG_1RF0RA_0LC0LC_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_17640_06 : ~halts (TM_from_str "1RB0LB_0LC---_1LG1LD_1RC0RE_0RA1RF_1LC0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RG1RD_1LC0LE_0LA1LF_1RC0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17640_07 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RG1LD_1LE1LE_1LF1LB_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LG1RD_1RE1RE_1RF1RB_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17640_08 : ~halts (TM_from_str "1RB0LB_0LC0RC_1RF0LD_1LE0LG_1LC1LB_0RA0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LC_1LF0RD_1RE0RG_1RC1RB_0LA0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17640_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG1LD_1LA---_1LC0RF_1LB1RB_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG1RD_1RA---_1RC0LF_1RB1LB_1LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_17640_10 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF1LD_1RC1RE_0RA0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RB_1RF1RD_1LC1LE_0LA0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17640_11 : ~halts (TM_from_str "1RB0LB_0RC0RF_0RD1RB_1LE1LB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LF_0LD1LB_1RE1RB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_17640_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD---_1LE0LC_0LG0LF_1RC1LC_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD---_1RE0RC_0RG0RF_1LC1RC_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17640_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_0RD1RC_1LE0LA_1LB0LF_---0LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_0LD1LC_1RE0RA_1RB0RF_---0RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_17640_14 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0LA0RF_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0RA0LF_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
