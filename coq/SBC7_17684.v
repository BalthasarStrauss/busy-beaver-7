(* SBC7_17684.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17684) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17684_00 : ~halts (TM_from_str "1RB---_0LB0LC_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17684_01 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RE_0LE0LD_0LF0LG_1RA1LC_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LE_0RE0RD_0RF0RG_1LA1RC_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17684_02 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LG_1LE1RB_0RC0LF_1LG1LA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RG_1RE1LB_0LC0RF_1RG1RA_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17684_03 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LC_1RE1LG_1LC1RF_1LE0RD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD0RC_1LE1RG_1RC1LF_1RE0LD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17684_04 : ~halts (TM_from_str "1RB---_0LC0LB_1LF1LD_1LE1RF_0LC1RB_0RD1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_1RF1RD_1RE1LF_0RC1LB_0LD1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17684_05 : ~halts (TM_from_str "1RB---_0LC0LC_0LF1RD_0RE0LB_1LC0RG_1RA1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RF1LD_0LE0RB_1RC0LG_1LA1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17684_06 : ~halts (TM_from_str "1RB---_0LC0LE_1LA0RD_1RE0RD_0LF0RG_1LB1LF_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RA0LD_1LE0LD_0RF0LG_1RB1RF_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17684_07 : ~halts (TM_from_str "1RB---_0LC0LE_1LD1LC_1RB0LB_0RF1RE_0RD1RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RD1RC_1LB0RB_0LF1LE_0LD1LG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17684_08 : ~halts (TM_from_str "1RB---_0LC0LE_1LE0RD_1LA1LD_0LG1RF_0RC0LB_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RE0LD_1RA1RD_0RG1LF_0LC0RB_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17684_09 : ~halts (TM_from_str "1RB---_0LC0LE_1LF1LD_1LE1RG_0LB0RE_1LG0RD_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1RF1RD_1RE1LG_0RB0LE_1RG0LD_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17684_10 : ~halts (TM_from_str "1RB---_0LC0LE_1RE0LD_0RC1LF_1LD1RD_0LD1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LE0RD_0LC1RF_1RD1LD_0RD1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17684_11 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB0LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB0RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17684_12 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_1LA1LF_1LB1LG_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_1RA1RF_1RB1RG_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17684_13 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_0RE1LA_1RF1LB_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_0LE1RA_1LF1RB_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17684_14 : ~halts (TM_from_str "1RB---_0LC0RD_0LD1LC_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RD1RC_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
