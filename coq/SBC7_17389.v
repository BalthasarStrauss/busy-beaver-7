(* SBC7_17389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_00 : ~halts (TM_from_str "1RB---_1LC0LA_0LD1RC_0LA1LE_0LG0RF_0LD1RG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD1LC_0RA1RE_0RG0LF_0RD1LG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_01 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1RD_1LF0RE_1RD0LA_0RD0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RF1LD_1RF0LE_1LD0RA_0LD0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_02 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1RD_1LF0RE_1RD0LA_1RA0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RF1LD_1RF0LE_1LD0RA_1LA0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_03 : ~halts (TM_from_str "1RB---_1LC0LE_0LA1RD_0LG0RE_0RF0LD_1LD0LA_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RA1LD_0RG0LE_0LF0RD_1RD0RA_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17389_04 : ~halts (TM_from_str "1RB---_1LC0LF_0RE1LD_0LC1LG_1RF0LC_1LC1RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LE1RD_0RC1RG_1LF0RC_1RC1LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C E [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17389_05 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0RD_0RE1RD_1LE1LB_1LB1LG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RA0LD_0LE1LD_1RE1RB_1RB1RG_0LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_06 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_---1RE_1LF0RG_1RB1LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_---1LE_1RF0LG_1LB1RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17389_07 : ~halts (TM_from_str "1RB---_1LC0LG_0RG0RD_0LF1RE_1LF0RC_1LB0LD_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LG0LD_0RF1LE_1RF0LC_1RB0RD_0RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17389_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RB0RD_0LF1RE_1LF0RC_1LB1LD_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB0LD_0RF1LE_1RF0LC_1RB1RD_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_0RA0RF_1RE0RF_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_0LA0LF_1LE0LF_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17389_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_1RA0RF_0LF0RC_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_1LA0LF_0RF0LC_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17389_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LG0LD_1LE1LE_1RF0LC_0LB0RC_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RG0RD_1RE1RE_1LF0RC_0RB0LC_0LG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17389_12 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE1LE_0LC0LE_0RG0RC_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE1RE_0RC0RE_0LG0LC_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17389_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LC1LA_1LF1RE_1RB1LG_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RC1RA_1RF1LE_1LB1RG_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17389_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LC1LA_1LF0RE_1LG1RB_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RC1RA_1RF0LE_1RG1LB_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.
