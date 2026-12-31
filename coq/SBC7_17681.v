(* SBC7_17681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17681_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RB1LD_1LA---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LB1RD_1RA---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17681_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE0LD_1LA---_0LF1LG_0RA0RE_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE0RD_1RA---_0RF1RG_0LA0LE_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17681_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RA0LD_1LE---_1RB1LC_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0LA0RD_1RE---_1LB1RC_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17681_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RA0LD_1LE1RF_0LC1LF_0RA0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_1LA0RD_1RE1LF_0RC1RF_0LA0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17681_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RG_1LE0LD_1LF0LA_0RE0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LG_1RE0RD_1RF0RA_0LE0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17681_05 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1LE0LD_0LA0LA_0LG0RB_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LF_1RE0RD_0RA0RA_0RG0LB_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=111 d1=011 d1a=- *)
Lemma sbc7_17681_06 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_0RC1LE_0LC1LF_1RA1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_0LC1RE_0RC1RF_1LA1RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17681_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1RB1LE_1LA1LE_0RD1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1LB1RE_1RA1RE_0LD1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17681_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1RB1LE_1LA1LF_0RD0LF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1LB1RE_1RA1RF_0LD0RF_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17681_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_1LA1LE_0RC1LD_---1RB_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_1RA1RE_0LC1RD_---1LB_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17681_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LE_1LA0LE_0LD0RE_0RG---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RE_1RA0RE_0RD0LE_0LG---_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17681_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_1RA0LE_1LA1LF_1RC---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_1LA0RE_1RA1RF_1LC---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17681_12 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD0LA_0LE0RG_0RF---_1LG0LE_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD0RA_0RE0LG_0LF---_1RG0RE_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17681_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0LF_0LA1LE_1LC0LF_0RC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0RF_0RA1RE_1RC0RF_0LC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17681_14 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RB_0LE0LE_1LA1LC_1RC---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LB_0RE0RE_1RA1RC_1LC---_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
