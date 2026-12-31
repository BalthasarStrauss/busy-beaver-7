(* SBC7_13041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13041_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LG0LE_1RB0RF_0LC1RE_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13041_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RE_0RE0LD_0LF1RB_1LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13041_02 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LE_1LC0LB_1LF0LC_1LA0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1RE_1RC0RB_1RF0RC_1RA0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_03 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RE_1RE1LB_1RF1LC_1RC0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13041_04 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0LA1LE_1LG1LF_0RF0RG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0RA1RE_1RG1RF_0LF0LG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_05 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_0LC0RG_0LB1RF_1LA0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_13041_06 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0LF_1LG0RE_1LB0RB_0LB0RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RC_0RD0RF_1RG0LE_1RB0LB_0RB0LG_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G B [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_13041_07 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RC_0RG1RE_1LF0LE_0LA0RB_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_13041_08 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RC_0RG1RE_1LF0LE_0LA1LD_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_09 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0RA_0LG0RE_1LC1RF_0RE0RF_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0RB0LA_0RG0LE_1RC1LF_0LE0LF_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_10 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LE_1LE0RF_0LB1RG_0LG1RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RE_1RE0LF_0RB1LG_0RG1LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_11 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LF_1LE0RF_0LB0LA_0LB1LG_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RF_1RE0LF_0RB0RA_0RB1RG_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_12 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0LG_1LE0RF_0LB1LA_1LG1RC_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RD_0LD0RG_1RE0LF_0RB1RA_1RG1LC_1LG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_13041_13 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LG_0RE0RD_0LF1RA_1RG0LF_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13041_14 : ~halts (TM_from_str "1RB---_1RC1LE_0RD1LG_1RE0LF_0LB1RF_0RA0LB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
