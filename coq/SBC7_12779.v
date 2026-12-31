(* SBC7_12779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12779_00 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1LF_0LE0RF_1RC1LA_1RG0LD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0RD1RF_0RE0LF_1LC1RA_1LG0RD_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_01 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RF_1RE0LC_0LC0RA_0RG---_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_02 : ~halts (TM_from_str "1RB---_1LB0RC_0LD0RD_1RE1LG_0RF0LC_1LC1LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12779_03 : ~halts (TM_from_str "1RB---_1LB0RC_1RD1LD_0LE0RG_0LF0RA_1LC0LE_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LD1RD_0RE0LG_0RF0LA_1RC0RE_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_12779_04 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1LD_0LC0LF_1RB0RD_0RG0LG_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12779_05 : ~halts (TM_from_str "1RB---_1LB0RC_1RG1LD_0LE1LA_0LF0RA_1LC0LE_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LG1RD_0RE1RA_0RF0LA_1RC0RE_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_06 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12779_07 : ~halts (TM_from_str "1RB---_1LB1LC_0RD1RD_0RG0LE_1LF1RC_1RG1LC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12779_08 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_0LB0RE_0RB0RC_1LG0LA_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_0RB0LE_0LB0LC_1RG0RA_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_09 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0LD_0RF1RE_0LC0RD_1LE1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12779_10 : ~halts (TM_from_str "1RB---_1LC---_0LD0RC_1RE1LG_0RF0LC_1LC0LA_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_0RD0LC_1LE1RG_0LF0RC_1RC0RA_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12779_11 : ~halts (TM_from_str "1RB---_1LC---_1RD0LD_0LE0RF_0RF0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1LD0RD_0RE0LF_0LF0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_12 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB---_0LG0LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB---_0RG0RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_13 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12779_14 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB1LD_0LG1LB_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB1RD_0RG1RB_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
