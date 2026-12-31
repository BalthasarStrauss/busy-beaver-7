(* SBC7_12688.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12688) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_00 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12688_01 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RE0LD_0RB0RE_0LF0RF_0LA1RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12688_02 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_0LG0RE_1RA1RF_0RC1RD_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat G C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_03 : ~halts (TM_from_str "1RB0LA_1RC0LD_0LB0LF_1RF1RE_1LA0RB_1RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12688_04 : ~halts (TM_from_str "1RB0LA_1RC0LD_0LB1LE_0LF1RE_1LB1RG_1RA0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12688_05 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0RE_0RC1LE_1RF0LA_1RG0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_06 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1LE_0RE1LA_1RF0RB_1RG1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_07 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_1RC1LA_0LA0RB_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12688_08 : ~halts (TM_from_str "1RB0LB_0LB1LC_0LD0LA_1LE0RF_1RD1LG_1RD1LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB1RC_0RD0RA_1RE0LF_1LD1RG_1LD1RE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_09 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1LD_1LE0RE_0LC1RG_0RE1RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RF1RD_1RE0LE_0RC1LG_0LE1LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_12688_10 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_0LE0LA_1LC0RC_1LE1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_0RE0RA_1RC0LC_1RE1LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12688_11 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RG1RD_0RE0RC_1LF1RA_0LA---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_12 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF---_1LG0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF---_1RG0LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_13 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF1LA_1LG0RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF1RA_1RG0LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12688_14 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF1LG_1LC0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF1RG_1RC0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
