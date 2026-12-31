(* SBC7_13204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13204_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RB0RD_0LF1RE_1LF0RC_1LB0LD_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LB0LD_0RF1LE_1RF0LC_1RB0RD_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13204_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF0LD_0RD0RF_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_13204_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0LC_1RA0RF_0LC0RC_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0RC_1LA0LF_0RC0LC_1LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13204_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_0LF0LF_1RG1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_0RF0RF_1LG1RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13204_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LE0RB_1RA1LF_0LG0LA_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_1RE0LB_1LA1RF_0RG0RA_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13204_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LC1LD_1LE0LC_1LF0LA_1RG1LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RC1RD_1RE0RC_1RF0RA_1LG1RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_13204_06 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_0RA0RB_0LF0LC_1LG0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE0RD_0LA0LB_0RF0RC_1RG0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [1;1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_13204_07 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1LD_0RB1LE_0LF0LC_1LG0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1RD_0LB1RE_0RF0RC_1RG0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13204_08 : ~halts (TM_from_str "1RB---_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LE0RG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RE0LG_0RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13204_09 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LB_1RA1RE_1RF1RF_0RC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13204_10 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1LC_1RF1LC_1RE1RC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13204_11 : ~halts (TM_from_str "1RB---_1LC1RC_0RG0LD_0LE1RD_1RF1LF_1RA0LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13204_12 : ~halts (TM_from_str "1RB---_1LC1RD_1LF1LA_1LE0RD_0RB0LC_1RD0LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RF1RA_1RE0LD_0LB0RC_1LD0RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13204_13 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1LA1LG_0RF0RG_1RB1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1RA1RG_0LF0LG_1LB1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13204_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1RE_0RB0LC_1LD1LG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1LE_0LB0RC_1RD1RG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
