(* SBC7_17588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LG_1LA0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RG_1RA0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0RF_1RB0RA_0LG1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0LF_1LB0LA_0RG1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LE_1LB0LG_1RB0LF_0RB---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RE_1RB0RG_1LB0RF_0LB---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_1LA1RC_1RB0RA_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RF_1RA1LC_1LB0LA_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RB0RA_0LA---_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LB0LA_0RA---_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RB0RE_0LA---_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LB0LE_0RA---_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17588_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RB0RE_0LA0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LB0LE_0RA0LC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17588_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RD0RA_0LA0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LD0LA_0RA0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17588_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RD0RA_0LA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LD0LA_0RA0LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17588_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB0LC_1RB0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB0RC_1LB0LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17588_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE1RB_1LF0LA_1RB0RD_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE1LB_1RF0RA_1LB0LD_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17588_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_0LB0LE_0RF0LB_0RG1RF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB---_0RB0RE_0LF0RB_0LG1LF_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17588_12 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_0LB0LE_1RF0LB_0RG1RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB---_0RB0RE_1LF0RB_0LG1LF_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17588_13 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_---0RE_0RF1RE_1LF1LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_---0LE_0LF1LE_1RF1RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17588_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_---0RE_0RF1RE_1LF1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_---0LE_0LF1LE_1RF1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
