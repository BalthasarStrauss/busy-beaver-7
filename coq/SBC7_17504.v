(* SBC7_17504.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17504) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17504_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LE_1LC0RG_1LF1LD_1LC0LA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0RE_1RC0LG_1RF1RD_1RC0RA_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17504_01 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RE_0LE0LD_0LF0LG_1RA1LC_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LE_0RE0RD_0RF0RG_1LA1RC_0LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17504_02 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RF_0LE0RG_0RA1LC_0LD1LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LF_0RE0LG_0LA1RC_0RD1RG_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17504_03 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RG_1LE0LD_1LF0LF_1LA0LG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LG_1RE0RD_1RF0RF_1RA0RG_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17504_04 : ~halts (TM_from_str "1RB---_0LC0LB_1RE0LD_1RC1LF_0RF0RF_1LB0RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1LE0RD_1LC1RF_0LF0LF_1RB0LG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17504_05 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RB_1RE1LB_1LF1RC_0LA0LG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LB_1LE1RB_1RF1LC_0RA0RG_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17504_06 : ~halts (TM_from_str "1RB---_0LC0LE_0RD0RD_1RE1LB_1LF1RC_1LA0LG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_0LD0LD_1LE1RB_1RF1LC_1RA0RG_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17504_07 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17504_08 : ~halts (TM_from_str "1RB---_0LC0LG_0RF0LD_0LE1RC_1RF1LB_1LD0RD_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LF0RD_0RE1LC_1LF1RB_1RD0LD_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17504_09 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1LB1LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1RB1RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17504_10 : ~halts (TM_from_str "1RB---_0LC0RC_0LD0LB_1LE1LF_0RF0RG_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_0RD0RB_1RE1RF_0LF0LG_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17504_11 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LG_1LC0RG_0RA1LE_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RG_1RC0LG_0LA1RE_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17504_12 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_1RE0LG_1LC0RF_1RD0RA_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_1LE0RG_1RC0LF_1LD0LA_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17504_13 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LC_0LE0LB_1RD1LE_0RA1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RC_0RE0RB_1LD1RE_0LA1LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17504_14 : ~halts (TM_from_str "1RB---_0LC0RF_1RD0LC_1LE0LD_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LD0RC_1RE0RD_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
