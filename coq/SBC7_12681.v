(* SBC7_12681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12681_00 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RG_0RE0LC_1LF1RA_0LC1RD_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=101110 d1a=- *)
Lemma sbc7_12681_01 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RE_0LE0RC_0RF0LE_1RG0LC_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12681_02 : ~halts (TM_from_str "1RB---_1RC1LD_0RD1LG_1LE0RF_0LB0LC_0LG1RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD1RG_1RE0LF_0RB0RC_0RG1LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12681_03 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RF_1LG1RE_0LC0LE_0RA0RC_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_12681_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LG_1LF1LB_0LC1RE_1RC---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RG_1RF1RB_0RC1LE_1LC---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12681_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0LC0RG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0RC0LG_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12681_06 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE0RE_0LB1RC_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE0LE_0RB1LC_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12681_07 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1LG_0LB1LA_0LC0RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1RG_0RB1RA_0RC0LG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12681_08 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE0RE_0LB1LA_0LG0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LE_1RE0LE_0RB1RA_0RG0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12681_09 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE1LA_0LB0RC_0LG0RC_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LE_1RE1RA_0RB0LC_0RG0LC_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12681_10 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RE_1LE1LA_0LB1LA_0LG0RC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LE_1RE1RA_0RB1RA_0RG0LC_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12681_11 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1LA_1LE0RE_0LB1LG_0LC0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1RA_1RE0LE_0RB1RG_0RC0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12681_12 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0LG_1LA1LE_0LC0LD_1RC0RG_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0RG_1RA1RE_0RC0RD_1LC0LG_0LG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12681_13 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LA1LE_1LB0LF_1RC1LB_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LF_1RA1RE_1RB0RF_1LC1RB_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12681_14 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RE_0LG0LE_1LD0RF_1RE1RC_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
