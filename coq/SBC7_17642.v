(* SBC7_17642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17642_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_---1LD_1LE1LG_0RB0LD_1RB1LA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_---1RD_1RE1RG_0LB0RD_1LB1RA_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_17642_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE0LD_0RC1LD_1LF---_1RG1LA_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RE0RD_0LC1RD_1RF---_1LG1RA_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17642_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_1LE---_1LA1LB_1RG1RG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_1RE---_1RA1RB_1LG1LG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17642_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_0LB0LB_1LA1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_0RB0RB_1RA1LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17642_04 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0RA_0RA0LE_0LD0LF_1LG0RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_1RD0LA_0LA0RE_0RD0RF_1RG0LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17642_05 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RF_0RG0LE_0LD0LF_0RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LF_0LG0RE_0RD0RF_0LG---_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17642_06 : ~halts (TM_from_str "1RB0LB_1RC1LC_1LD0LE_1LA1LD_1RF0LG_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RC_1RD0RE_1RA1RD_1LF0RG_1LG---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D B [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17642_07 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0LA_1LE0RB_1LC0RG_0LG---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0RA_1RE0LB_1RC0LG_0RG---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17642_08 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD1LE_0LA1LD_---0RB_1LF0RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD1RE_0RA1RD_---0LB_1RF0LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17642_09 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0LA_1RE0LG_1LC0RF_0RG0RA_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0RA_1LE0RG_1RC0LF_0LG0LA_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17642_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0LC_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0RC_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17642_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0LC_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0RC_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17642_12 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_0RE0RF_1LG1RF_1RD0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RE_0LE0LF_1RG1LF_1LD0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17642_13 : ~halts (TM_from_str "1RB0LC_0LA0LG_0RD---_1LE0RG_0RF1LA_1RD0RF_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RG_0LD---_1RE0LG_0LF1RA_1LD0LF_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17642_14 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD1LG_1LA0LB_1RF0RE_1LA0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD1RG_1RA0RB_1LF0LE_1RA0LE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
