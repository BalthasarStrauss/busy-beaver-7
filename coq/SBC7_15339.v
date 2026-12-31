(* SBC7_15339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15339_00 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15339_01 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RG0RD_1LE0RG_1RA1RC_---0LA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15339_02 : ~halts (TM_from_str "1RB1LB_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15339_03 : ~halts (TM_from_str "1RB1LB_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_15339_04 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LD0RD_0RE1LD_1LB1RF_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15339_05 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LE0RD_0RC0RE_0LF0LD_1LA---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_1RE0LD_0LC0LE_0RF0RD_1RA---_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15339_06 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LB_0LE1RG_1RC1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0RB_0RE1LG_1LC1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15339_07 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LB_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15339_08 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LE_1LE0RE_0LG1RF_0RD0LA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0RE_1RE0LE_0RG1LF_0LD0RA_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15339_09 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0RF_0RE0LF_1LF0LA_0LG1RE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0LF_0LE0RF_1RF0RA_0RG1LE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15339_10 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0RF_0RE0LF_1LF0RA_0LG1RE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0LF_0LE0RF_1RF0LA_0RG1LE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15339_11 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0LD_0LE1RG_1RG1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0RD_0RE1LG_1LG1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15339_12 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0LE_1LE0RE_0LG1RF_0RD0LA_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0RE_1RE0LE_0RG1LF_0LD0RA_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_15339_13 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0LF_1LE0LG_0RA1LD_1RE1LE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0RF_1RE0RG_0LA1RD_1LE1RE_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15339_14 : ~halts (TM_from_str "1RB1LB_0RC---_1LD0RD_0LE1LB_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD0LD_0RE1RB_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
