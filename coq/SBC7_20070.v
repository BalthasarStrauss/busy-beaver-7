(* SBC7_20070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20070_00 : ~halts (TM_from_str "1RB1RC_0LA---_0LC1LD_1LE0LB_1RF0RC_1RC1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20070_01 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20070_02 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20070_03 : ~halts (TM_from_str "1RB1RC_0LA---_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20070_04 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RF_0LE0LB_1LF0LG_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20070_05 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RG_1LE1RF_0LF1LA_1RC0LC_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20070_06 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RG_1RE0LF_1LD1RG_1LD1RE_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20070_07 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RG_1RE0LF_1LD1RG_1LD1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20070_08 : ~halts (TM_from_str "1RB1RC_0LA---_0RD1RE_1LE1RG_0LF0RC_0RB0LC_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20070_09 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_0LE1RD_1RG1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_0RE1LD_1LG1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20070_10 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_1LE1RD_0RA1LF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_1RE1LD_0LA1RF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20070_11 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_1LE0LD_1RC1LG_0RE0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_1RE0RD_1LC1RG_0LE0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20070_12 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_1LE0LD_1RC1LG_1LC0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_1RE0RD_1LC1RG_1RC0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20070_13 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LE_1LE1RF_1LA0LC_0RG---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20070_14 : ~halts (TM_from_str "1RB1RC_0LA0LB_0LD0LG_1RF1LE_1LC0RC_0RE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RB_0RD0RG_1LF1RE_1RC0LC_0LE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
