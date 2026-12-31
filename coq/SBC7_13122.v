(* SBC7_13122.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13122) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13122_00 : ~halts (TM_from_str "1RB---_0LB0LC_0RD0LF_0LE0RF_1RF0LF_0RG1RA_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13122_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13122_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13122_03 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1RB_1LE1RG_1RC1LF_1RE0LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13122_04 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LD_1RE0RB_1LC1RF_1RG0RE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13122_05 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LD_0LG0RE_1RF1LA_1LG0RE_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RD_0RG0LE_1LF1RA_1RG0LE_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13122_06 : ~halts (TM_from_str "1RB---_0LC---_0LF1LD_1RE0LF_1LG1RC_0LG0RF_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RF1RD_1LE0RF_1RG1LC_0RG0LF_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13122_07 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RE_1RC1LG_1LD1LE_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LE_1LC1RG_1RD1RE_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13122_08 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RE_1RC1LG_1LD1RC_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LE_1LC1RG_1RD1LC_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13122_09 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_13122_10 : ~halts (TM_from_str "1RB---_0LC0LA_1RF1RD_1LE1LG_0LB0LF_1LD1LF_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF1LD_1RE1RG_0RB0RF_1RD1RF_1LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13122_11 : ~halts (TM_from_str "1RB---_0LC0LB_1LF1LD_0RE1LB_0LA0RF_1RG0LE_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1RF1RD_0LE1RB_0RA0LF_1LG0RE_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13122_12 : ~halts (TM_from_str "1RB---_0LC0LC_0LE0RD_1RE0RA_1RF0LF_0RG1LC_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13122_13 : ~halts (TM_from_str "1RB---_0LC0LC_0LF0RD_1RE1LB_1LB1RG_1LD0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF0LD_1LE1RB_1RB1LG_1RD0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13122_14 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1LD_1RE0LF_1LG1RC_0LG0RD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1RD_1LE0RF_1RG1LC_0RG0LD_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
