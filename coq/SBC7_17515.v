(* SBC7_17515.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17515) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17515_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE1RE_0RF0LG_1LB1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE1LE_0LF0RG_1RB1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17515_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LG_0LC1LC_0RD0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RG_0RC1RC_0LD0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17515_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_0LE1LA_0RF0LC_1LG1RC_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_0RE1RA_0LF0RC_1RG1LC_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17515_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RD0LB_1RA0LG_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RF_0LD0RB_1LA0RG_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17515_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RF0LB_1RA0LF_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RF_0LF0RB_1LA0RF_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17515_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RB1LE_1RB0LC_1RC0LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_0LB1RE_1LB0RC_1LC0RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17515_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LG0RB_0LE0RF_1LF1LC_1LA1RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RG0LB_0RE0LF_1RF1RC_1RA1LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17515_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0RB_0LE0RD_1RA1LF_0LG0LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LE0LB_0RE0LD_1LA1RF_0RG0RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17515_08 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1RC_1RB0LB_1LD1LF_1RE0RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RD1LC_1LB0RB_1RD1RF_1LE0LG_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17515_09 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RG0LE_0LB0RC_0LD0RC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LG0RE_0RB0LC_0RD0LC_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17515_10 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0RD_1LB1RE_1RC0LB_1LE0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0LD_1RB1LE_1LC0RB_1RE0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17515_11 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0RD_1RF1RC_0LA0LF_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0LD_1LF1LC_0RA0RF_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_17515_12 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0LD_0LE1LA_0RB0RG_1LA1LB_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RF0RD_0RE1RA_0LB0LG_1RA1RB_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G F C [0] [1] [1;0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17515_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0LD_0RD1RE_1RC0RD_0LA1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RF0RD_0LD1LE_1LC0LD_0RA1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17515_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LE1RD_0LG0RB_1RB0LF_1RE1LD_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RE1LD_0RG0LB_1LB0RF_1LE1RD_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.
