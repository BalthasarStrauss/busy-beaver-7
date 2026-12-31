(* SBC7_17451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17451_00 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0RG_0RE1LG_0LF1RB_1LD0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0LG_0LE1RG_0RF1LB_1RD0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17451_01 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LG_1LE0LB_1RB1LC_0LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0RG_1RE0RB_1LB1RC_0RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17451_02 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0LG_1LE0LB_1RB1LC_0LG0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0RG_1RE0RB_1LB1RC_0RG0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17451_03 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1LA_1LE0LF_0RC1LC_0LE0LG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD1RA_1RE0RF_0LC1RC_0RE0RG_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17451_04 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LF_1LE1RB_1LC0LE_0LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RF_1RE1LB_1RC0RE_0RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17451_05 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LF_1LE1RB_1LC0LE_0LG0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RF_1RE1LB_1RC0RE_0RG0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17451_06 : ~halts (TM_from_str "1RB---_1LB0LC_0RD0LD_1LE0RG_0LF0RE_1RC1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_0LD0RD_1RE0LG_0RF0LE_1LC1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17451_07 : ~halts (TM_from_str "1RB---_1LB0RC_0RE0RD_1LE1RB_1LF1LA_1LG0LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0LE0LD_1RE1LB_1RF1RA_1RG0RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17451_08 : ~halts (TM_from_str "1RB---_1LB0RC_1RG0RD_1LE1RB_1LF1LA_1LG0LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LG0LD_1RE1LB_1RF1RA_1RG0RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_17451_09 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LF_0LB0RE_0RB0RC_1LG0LA_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_1LD0RF_0RB0LE_0LB0LC_1RG0RA_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17451_10 : ~halts (TM_from_str "1RB---_1LB1RC_1LD0RB_1LE1RD_0LA1LF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1RD0LB_1RE1LD_0RA1RF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17451_11 : ~halts (TM_from_str "1RB---_1LC0LA_0LE0RD_0LA1RE_1RF0RB_1LF1LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RE0LD_0RA1LE_1LF0LB_1RF1RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17451_12 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0RD_0LF1RE_0RC0LD_1RE1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD0LD_0RF1LE_0LC0RD_1LE1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17451_13 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LA_0RE0LG_1LB1RF_1LF0RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RA_0LE0RG_1RB1LF_1RF0LG_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17451_14 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE1LB_1LC0LG_1RG0RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE1RB_1RC0RG_1LG0LF_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.
