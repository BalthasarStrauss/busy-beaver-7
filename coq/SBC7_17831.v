(* SBC7_17831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=111 d1=011 d1a=- *)
Lemma sbc7_17831_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD0RB_0RC1LE_0LC1LF_1RA1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD0LB_0LC1RE_0RC1RF_1LA1RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17831_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RC_0LF0LE_1LD1RF_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LC_0RF0RE_1RD1LF_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17831_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LE0RA_1LA0RC_1RG---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RE0LA_1RA0LC_1LG---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17831_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LG1LE_---1LA_0RA0LA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RG1RE_---1RA_0LA0RA_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17831_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RB_0LG1LE_---1LA_0RA0LA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LB_0RG1RE_---1RA_0LA0RA_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17831_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LB_1RA0LE_0LD1LF_1LA0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RB_1LA0RE_0RD1RF_1RA0RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17831_06 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LE0RE_1LF0LG_0LC1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RE0LE_1RF0RG_0RC1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17831_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RE_1LG1RE_0RB0LC_0LA---_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LE_1RG1LE_0LB0RC_0RA---_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17831_08 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RB_1LE1LB_0RC0LF_0LA1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LB_1RE1RB_0LC0RF_0RA1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17831_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LA_1RB0LF_0LG1LC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RA_1LB0RF_0RG1RC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17831_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LC_1LG0LF_0LA1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RC_1RG0RF_0RA1RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17831_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LF0LE_0RD---_1RC0LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RF0RE_0LD---_1LC0RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17831_12 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD0LG_1LA1LF_1LC---_0LD0RF_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB0LC_1LD0RG_1RA1RF_1RC---_0RD0LF_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17831_13 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE1RF_0RF0RD_0LA1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE1LF_0LF0LD_0RA1LG_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17831_14 : ~halts (TM_from_str "1RB0LE_0LC0LF_1LA0RD_1RC0LD_1LB0LG_0LA1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0RF_1RA0LD_1LC0RD_1RB0RG_0RA1LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
