(* SBC7_14455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_00 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD1LD_0LB0RG_1RF1LE_---0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_01 : ~halts (TM_from_str "1RB0LG_1RC1LF_0LD---_0LB1RE_0RF1LA_1LD0RD_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0RD---_0RB1LE_0LF1RA_1RD0LD_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_02 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD---_1LE0RE_0LB0RC_0LG1RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD---_1RE0LE_0RB0LC_0RG1LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14455_03 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_04 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_05 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD0LA_1LE0RE_0LB1RC_1LE0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD0RA_1RE0LE_0RB1LC_1RE0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_06 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD0LA_1LE0RE_0LB1RC_1LE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD0RA_1RE0LE_0RB1LC_1RE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14455_07 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD0RD_0LE1RB_1RF0RG_1LA0LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD0LD_0RE1LB_1LF0LG_1RA0RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_14455_08 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD0RD_0LE1RB_1RF1RF_1LA0LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD0LD_0RE1LB_1LF1LF_1RA0RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_09 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1LB_1LE0RE_0LB0RE_0LA1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1RB_1RE0LE_0RB0LE_0RA1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_10 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD1LB_1LE0RE_0LB1LC_0LA1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD1RB_1RE0LE_0RB1RC_0RA1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14455_11 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0LA_0RB1RE_---0RF_1LG0RG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0RA_0LB1LE_---0LF_1RG0LG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14455_12 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RB_0LA1LE_1RA0LC_0LD0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LB_0RA1RE_1LA0RC_0RD0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14455_13 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD1LF_0LF0LE_---1LF_0LA0RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD1RF_0RF0RE_---1RF_0RA0LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14455_14 : ~halts (TM_from_str "1RB0LG_1RC1LG_1LD---_1RF1LE_0LF0LC_0LA0RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RG_1RD---_1LF1RE_0RF0RC_0RA0LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
