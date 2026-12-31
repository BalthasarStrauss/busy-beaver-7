(* SBC7_17452.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17452) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17452_00 : ~halts (TM_from_str "1RB---_1LC0LC_0LE1LD_0LE0LB_1LF0RG_0RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RE1RD_0RE0RB_1RF0LG_0LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17452_01 : ~halts (TM_from_str "1RB---_1LC0LC_0RC1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LC1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17452_02 : ~halts (TM_from_str "1RB---_1LC0LC_0RE1LD_0LE0LB_1LF0RG_0RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE1RD_0RE0RB_1RF0LG_0LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17452_03 : ~halts (TM_from_str "1RB---_1LC0LC_0RE1LD_0LE0LB_1LF0RG_1RE0LA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE1RD_0RE0RB_1RF0LG_1LE0RA_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17452_04 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LB_1LE0RG_0LF1RE_1RC1LG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RB_1RE0LG_0RF1LE_1LC1RG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17452_05 : ~halts (TM_from_str "1RB---_1LC0LE_0RC1RD_1LE0RD_0LF0LA_0RB1LG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0LC1LD_1RE0LD_0RF0RA_0LB1RG_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17452_06 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LF1LG_1LG0LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RF1RG_1RG0RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17452_07 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0RD_0RE1RD_1LF1LB_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LD0LD_0LE1LD_1RF1RB_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17452_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1RD_0LE0LE_1LB0RC_1LG0LB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE1LD_0RE0RE_1RB0LC_1RG0RB_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17452_09 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RF_0RA0RF_0LD0RC_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LF_0LA0LF_0RD0LC_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17452_10 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB0RF_0RA0RF_0LD0RC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB0LF_0LA0LF_0RD0LC_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17452_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_1RA0RF_0RG0RC_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_1LA0LF_0LG0LC_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17452_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_1RA0RF_1RG0RC_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_1LA0LF_1LG0LC_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_17452_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LD_0RB0RF_1RA0RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RD_0LB0LF_1LA0LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17452_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LA_0RC0RC_1LG1RE_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RA_0LC0LC_1RG1LE_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.
