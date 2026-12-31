(* SBC7_17685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17685_00 : ~halts (TM_from_str "1RB---_0LC0RD_0LF1LA_0RE1LB_1LC1RB_1LG0LF_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF1RA_0LE1RB_1RC1LB_1RG0RF_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17685_01 : ~halts (TM_from_str "1RB---_0LC0RD_0LF1LA_0RE1LB_1LC1RB_1LG0RB_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF1RA_0LE1RB_1RC1LB_1RG0LB_0LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17685_02 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RG_1RA1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LG_1LA1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17685_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RB1LD_1LE0LC_0LF1LA_0RG0LE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LB1RD_1RE0RC_0RF1RA_0LG0RE_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [0] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17685_04 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE0LA_1LB1LG_1LG0LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF0LD_0LE0RA_1RB1RG_1RG0RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17685_05 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LD_0LA1LF_1LG1LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RD_0RA1RF_1RG1RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17685_06 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LD_0LA1LF_1LG1LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RD_0RA1RF_1RG1RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_17685_07 : ~halts (TM_from_str "1RB---_0LC1LE_1LF1LD_1LA1RG_0LB1LB_0RD0LG_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RF1RD_1RA1LG_0RB1RB_0LD0RG_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17685_08 : ~halts (TM_from_str "1RB---_0LC1LF_1LD0RD_1RE0LG_1LF1RB_1RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RD0LD_1LE0RG_1RF1LB_1LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17685_09 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1RD_1LE0LE_1LF1LD_1LB0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1LE1LD_1RE0RE_1RF1RD_1RB0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17685_10 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LD_0LE1RF_1RF1LG_0RG0LC_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LD_1RA1RD_0RE1LF_1LF1RG_0LG0RC_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17685_11 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1LB0RB_1RC1LG_0RD0LG_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RE1RD_1RB0LB_1LC1RG_0LD0RG_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17685_12 : ~halts (TM_from_str "1RB---_0LC1RF_1LF1LD_1RE0RG_0RC0RD_1LD1LG_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RF1RD_1LE0LG_0LC0LD_1RD1RG_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17685_13 : ~halts (TM_from_str "1RB---_0RC0LA_1RD1LG_1LE0LB_0LC1RF_0RD0LE_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1LD1RG_1RE0RB_0RC1LF_0LD0RE_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17685_14 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0RA_0LA1LF_1LB0LA_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0LA_0RA1RF_1RB0RA_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
