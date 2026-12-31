(* SBC7_17815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17815_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0LE_1RA0LG_1RD0RA_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0RE_1LA0RG_1LD0LA_0LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17815_01 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE1LE_0LF0LB_0RG0RA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1LE1RE_0RF0RB_0LG0LA_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17815_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LE0LD_1LE1RF_1RB1LG_0RE0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RE0RD_1RE1LF_1LB1RG_0LE0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17815_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0LE1LG_1LB0LB_0RG1LE_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1LB0RD_0RE1RG_1RB0RB_0LG1RE_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17815_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE0LA_0LF0LF_1RF0RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1RE0RA_0RF0RF_1LF0LG_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17815_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17815_06 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LE_1RG1LE_0RC1LF_0LG0LC_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0RE_1LG1RE_0LC1RF_0RG0RC_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17815_07 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_0LF1RE_0LB0RC_0LA0LG_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_0RF1LE_0RB0LC_0RA0RG_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17815_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LB0LE_1LF1LC_0RC0LG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RB0RE_1RF1RC_0LC0RG_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17815_09 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RC_0RG0LE_1LB0RA_0LD1LE_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LC_0LG0RE_1RB0LA_0RD1RE_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17815_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RE_1LB0LD_0LE0RA_1RB0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LE_1RB0RD_0RE0LA_1LB0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17815_11 : ~halts (TM_from_str "1RB---_1RC0LG_0LD1LE_0RF1LC_0LF1LA_1RG0LD_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0RD1RE_0LF1RC_0RF1RA_1LG0RD_1RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17815_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_1LA0RE_0LB1RF_1LB1RC_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_1RA0LE_0RB1LF_1RB1LC_1RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17815_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_0LG1LE_0LF0RF_0LC1RC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_0RG1RE_0RF0LF_0RC1LC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17815_14 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1LD_1LC0LE_1LF1LA_1RD0RC_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1RD_1RC0RE_1RF1RA_1LD0LC_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
