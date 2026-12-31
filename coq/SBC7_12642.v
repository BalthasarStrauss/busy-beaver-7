(* SBC7_12642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12642_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12642_01 : ~halts (TM_from_str "1RB---_0LB0LC_0LD1LF_0LE0RF_1RC1LA_1RG0LD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_0RD1RF_0RE0LF_1LC1RA_1LG0RD_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12642_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_0RE1LB_1LF0RG_0LC0LA_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RE_0LE1RB_1RF0LG_0RC0RA_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12642_03 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LF_1LE0RF_0LC1RD_0LG0RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RF_1RE0LF_0RC1LD_0RG0LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12642_04 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_0RE0LA_1LF0RF_0LC1LD_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RG_0LE0RA_1RF0LF_0RC1RD_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12642_05 : ~halts (TM_from_str "1RB---_0LB0RC_0RD0LB_1LE0RE_0LF1LA_1LG0LF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0LD0RB_1RE0LE_0RF1RA_1RG0RF_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12642_06 : ~halts (TM_from_str "1RB---_0LB0RC_0RD0LD_0LE1RF_1RF1LG_0RG0LC_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0LD0RD_0RE1LF_1LF1RG_0LG0RC_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12642_07 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0LG_0LE1RF_0RF1LC_1LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0RG_0RE1LF_0LF1RC_1RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12642_08 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LG_0RE0LF_1LF1LC_0LC0RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12642_09 : ~halts (TM_from_str "1RB---_0LB1LC_0RD0LA_1LG0RE_0LF1RB_1RC1LD_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0LD0RA_1RG0LE_0RF1LB_1LC1RD_0RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12642_10 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LF_1LG1RE_0LF1LC_0LG0RC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RF_1RG1LE_0RF1RC_0RG0LC_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12642_11 : ~halts (TM_from_str "1RB---_0LB1RC_0LD1LA_1RF1LE_0LF0RG_0RG0LC_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0RD1RA_1LF1RE_0RF0LG_0LG0RC_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12642_12 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE1LC_1RC1LG_1LD0RD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE1RC_1LC1RG_1RD0LD_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12642_13 : ~halts (TM_from_str "1RB---_0LC0LA_1LE1LD_0LE0RD_1RF1LG_1RC0LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1RE1RD_0RE0LD_1LF1RG_1LC0RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12642_14 : ~halts (TM_from_str "1RB---_0LC0LC_0LD1LC_1RE1RG_1RF0RD_1RA1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
