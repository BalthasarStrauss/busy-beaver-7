(* SBC7_17426.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17426) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17426_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LD_0LE---_1LF1RB_1LA0LC_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD0RD_0RE---_1RF1LB_1RA0RC_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17426_01 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LC_1LE0LA_1LF1RG_0RE---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RC_1RE0RA_1RF1LG_0LE---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17426_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_0LE0LF_1LC1LB_0LG0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1LF0RD_0RE0RF_1RC1RB_0RG0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17426_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA1LD_1LB0RB_0LG0LF_1RC---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_0LA1RD_1RB0LB_0RG0RF_1LC---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17426_04 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LC_1LE0LA_1LF1RG_0RG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RC_1RE0RA_1RF1LG_0LG---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17426_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD1LB_0LE0LA_1RD1RF_0RA0LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD1RB_0RE0RA_1LD1LF_0LA0RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17426_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RF0LD_1RA1LE_0LG0LF_1LD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LF0RD_1LA1RE_0RG0RF_1RD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17426_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LE0LD_0LA0LF_0LC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RE0RD_0RA0RF_0RC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17426_08 : ~halts (TM_from_str "1RB0RF_0LC1LF_---1LD_1LE1RB_1RA0LG_1LG0RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RF_---1RD_1RE1LB_1LA0RG_1RG0LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17426_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE1LD_1LF0RD_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE1RD_1RF0LD_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17426_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1LA_1LE1LD_1RA1LC_0RG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_0RD1RA_1RE1RD_1LA1RC_0LG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17426_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LB_1RE0LC_---0RF_0LG1RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RB_1LE0RC_---0LF_0RG1LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17426_12 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1LE_1LC---_0LA0LG_1RB1LE_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1RE_1RC---_0RA0RG_1LB1RE_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17426_13 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_1LB0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_1RB0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17426_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1LE1LD_1RA0LG_0RC0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1LD_1RE1RD_1LA0RG_0LC0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
