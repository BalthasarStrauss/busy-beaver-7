(* SBC7_17499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17499_00 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RE_1LB0LD_0LE0RF_1RB---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LE_1RB0RD_0RE0LF_1LB---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17499_01 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1RA_---1LE_0LG1LF_1LB0LD_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1LA_---1RE_0RG1RF_1RB0RD_0LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17499_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1RB1LE_1LA1LE_0RA1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1LB1RE_1RA1RE_0LA1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17499_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_1LA1LE_1RC1LD_---1RB_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_1RA1RE_1LC1RD_---1LB_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17499_04 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RE_1LB0LD_1LE1LF_1RG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LE_1RB0RD_1RE1RF_1LG---_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17499_05 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD0RB_1LE1LB_1LF1LA_---1RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RC_0LD0LB_1RE1RB_1RF1RA_---1LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17499_06 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_---0LE_1LA1LF_0LE0RF_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_---0RE_1RA1RF_0RE0LF_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17499_07 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0LF_0LA0LE_1LC0LF_0RC0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0RF_0RA0RE_1RC0RF_0LC0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17499_08 : ~halts (TM_from_str "1RB0RA_0RC0LA_0RD0RD_1LE1LF_1LC0LE_0LG---_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RA_0LD0LD_1RE1RF_1RC0RE_0RG---_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17499_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RG_1LE---_1LB0RB_0LD0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD1LG_1RE---_1RB0LB_0RD0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17499_10 : ~halts (TM_from_str "1RB0RA_0RC0RA_1RD---_1LE0LG_1RA0LF_1LD1LD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LA_1LD---_1RE0RG_1LA0RF_1RD1RD_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17499_11 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_1LE---_1LF0LD_0LA1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD1LF_1RE---_1RF0RD_0RA1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17499_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LF_1LE0LA_1LF0LE_1RD1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD0RF_1RE0RA_1RF0RE_1LD1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_17499_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD0RB_1LE0RF_1LF---_0LG1LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0LD0LB_1RE0LF_1RF---_0RG1RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [0;0;1] [1] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17499_14 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LC1LD_0LA0LE_0LF0LC_0LA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RC1RD_0RA0RE_0RF0RC_0RA0RG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
