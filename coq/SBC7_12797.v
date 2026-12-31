(* SBC7_12797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12797_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0LD_0LE1LG_0LF0RC_0RG1LB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RE0RD_0RE1RG_0RF0LC_0LG1RB_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12797_01 : ~halts (TM_from_str "1RB---_1LC1RD_1LF0RD_1RC1RE_1LF0RC_1LG0LE_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12797_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0RB1LA_0RC0LD_1RG0LG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12797_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0RC1RE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0LC1LE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12797_04 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1LA_1LF1RA_1RB0RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_12797_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0LD_1LC0RE_1RG1LF_0LE0RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_12797_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RB0RD_0RF0RA_0RG0LB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12797_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD1RF_0LG0LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD1LF_0RG0RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12797_08 : ~halts (TM_from_str "1RB---_1LC1RE_1LG0RD_0LF1LA_1LF0RE_0RB0LC_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RG0LD_0RF1RA_1RF0LE_0LB0RC_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12797_09 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1LC1RA_1LC0RF_1RB1RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12797_10 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0RD_1RA1RE_0RF0RC_1LG0LF_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12797_11 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1RD_1RC1LE_0RG0LF_0LD1RF_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12797_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RG0LB_0LF0LF_1RD1RA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12797_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1RD_0RB0LC_0RG1LF_0LD1LG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RE1LD_0LB0RC_0LG1RF_0RD1RG_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12797_14 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_1LE---_1RB0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_1RE---_1LB0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
