(* SBC7_12740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_00 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LD_0RE1RF_1LF1RA_0LC0RG_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12740_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LB_1RE0LF_1LF0RA_1LD0LF_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0LE_1LE1LB_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0RE_1RE1RB_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12740_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_1RC1RE_1RF0LF_1RA1LE_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12740_04 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0RG_0RE0LF_0LF0RA_1LB0RD_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12740_05 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_0LE0RB_0LF0LC_1LA0RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LF_0RE0LB_0RF0RC_1RA0LG_1LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_06 : ~halts (TM_from_str "1RB---_1RC1LC_1LD1LE_0LE0RE_1RG1LF_0LG1LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_1RD1RE_0RE0LE_1LG1RF_0RG1RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_07 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LG_1LE0RF_0LB1LA_0LG1RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RG_1RE0LF_0RB1RA_0RG1LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_12740_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LC0LB_0RF0LG_1RG1RC_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LE_0RC0RB_0LF0RG_1LG1LC_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12740_09 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0LF0RE_1RF1RD_1LG0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0RF0LE_1LF1LD_1RG0RC_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_10 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LD_1LA1RF_0LB0LF_0RG1LG_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12740_11 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RF_1LE0RC_1LG0LF_1LE0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_12 : ~halts (TM_from_str "1RB---_1RC1LF_0LD0LG_0LB1RE_0RF0LC_1LG0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0RD0RG_0RB1LE_0LF0RC_1RG0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_12740_13 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1LC_0LG0LC_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1RC_0RG0RC_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12740_14 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RD_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LD_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
