(* SBC7_19931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19931_00 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RB_1LG1LE_1LF0LA_0LC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LB_1RG1RE_1RF0RA_0RC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19931_01 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LD0RG_1LA0LE_0LD0LF_0RG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RB_1RD0LG_1RA0RE_0RD0RF_0LG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19931_02 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LD0LF_1LA0RE_1RD1LE_1LC0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0RD0RF_1RA0LE_1LD1RE_1RC0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19931_03 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LD0LF_1LA0RE_1RD1LE_1LC1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0RD0RF_1RA0LE_1LD1RE_1RC1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19931_04 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0LF_0LB1RC_0RG---_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0RF_0RB1LC_0LG---_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19931_05 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB0LF_0RG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB0RF_0LG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19931_06 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LG_1LE0RF_0RA0LC_0LB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1RG_1RE0LF_0LA0RC_0RB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19931_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1LG_1LE0RF_0RA0LC_0LB1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1RG_1RE0LF_0LA0RC_0RB1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19931_08 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1RA_1LE0RE_0LB0LF_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1LA_1RE0LE_0RB0RF_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19931_09 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LB0RA_---1LE_1LF0LA_1RC0LG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_1RB0LA_---1RE_1RF0RA_1LC0RG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19931_10 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD1RC_1LE0RB_0LA---_1RF0LG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19931_11 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD1RC_1LE0RB_0LA---_1RF0LG_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19931_12 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD1RC_1LE0RB_0LA---_1RF0LG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19931_13 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD---_1LE0RF_0RA0LF_0LB1LC_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD---_1RE0LF_0LA0RF_0RB1RC_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_19931_14 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LC_0LE0RA_1LA0LB_0RE1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RC_0RE0LA_1RA0RB_0LE1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
