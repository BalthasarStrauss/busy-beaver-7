(* SBC7_17438.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17438) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17438_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_0LE0RA_1LA0LG_1RC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_0RE0LA_1RA0RG_1LC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17438_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RA_1LE0RE_1RC0LG_1RB0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LA_1RE0LE_1LC0RG_1LB0RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17438_02 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LG0LD_1LA---_0LF0RE_1LE0RA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LE_0RG0RD_1RA---_0RF0LE_1RE0LA_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17438_03 : ~halts (TM_from_str "1RB1LC_1RC---_0LC0RD_1LE0RF_0LF0LE_0LA0LG_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_0RC0LD_1RE0LF_0RF0RE_0RA0RG_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17438_04 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LF_1LE0RG_1LC1LF_0LA1RB_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RF_1RE0LG_1RC1RF_0RA1LB_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17438_05 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RE_1LB1LG_1LA0RC_1RE---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LE_1RB1RG_1RA0LC_1LE---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_17438_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD0LE_1LE0RG_0LF---_0LA0LC_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD0RE_1RE0LG_0RF---_0RA0RC_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17438_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17438_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA0LG_0RF1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA0RG_0LF1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_17438_09 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_1LE0LF_1RD1LC_0RG1LA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_1RE0RF_1LD1RC_0LG1RA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17438_10 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD0RE_1LB1LG_1LA0LF_0RG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD0LE_1RB1RG_1RA0RF_0LG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17438_11 : ~halts (TM_from_str "1RB1LD_0RC1LC_0RD0RF_0LE0LG_1LA0LC_1RC1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RC_0LD0LF_0RE0RG_1RA0RC_1LC1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17438_12 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD0LF_1LE0RG_1LC1LF_0LA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RD_1LD0RF_1RE0LG_1RC1RF_0RA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17438_13 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0RB---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0LB---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17438_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1RB_0LE---_0RA1LF_1LG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1LB_0RE---_0LA1RF_1RG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
