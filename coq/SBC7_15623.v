(* SBC7_15623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15623_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE0RA_0LG1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15623_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE0RA_0RF1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15623_02 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE0RA_1LD1RF_1RA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15623_03 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0RF_1RE0RA_1LD1RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15623_04 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LB_1LE0RE_0RF0LC_1RB1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RB_1RE0LE_0LF0RC_1LB1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15623_05 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LB_1LE0RE_0RF0LC_1RB1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RB_1RE0LE_0LF0RC_1LB1RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15623_06 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1RE1LD_0LA1RF_---0RB_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15623_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LB_1RE1LD_0LA1RF_---0RB_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15623_08 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD1LE_0RE0LB_0LA1LF_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB0RC_1LD1RE_0LE0RB_0RA1RF_0LG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15623_09 : ~halts (TM_from_str "1RB1LC_1LB0RA_0LD1RG_1RE0LA_0RF0RC_1LC1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_15623_10 : ~halts (TM_from_str "1RB1LC_1LB1LA_0LD0RF_0LE0LD_1RF1LC_0RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_0RD0LF_0RE0RD_1LF1RC_0LG0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15623_11 : ~halts (TM_from_str "1RB1LC_1LB1LA_0LD1RF_1RE0LG_0RB---_0LG0RC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_0RD1LF_1LE0RG_0LB---_0RG0LC_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15623_12 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_0RE0LG_1RF1LE_1LB1RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_0LE0RG_1LF1RE_1RB1LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15623_13 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_0LE0RF_0LA0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_0RE0LF_0RA0LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15623_14 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD---_1RE0LF_1LB0RF_0LA0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD---_1LE0RF_1RB0LF_0RA0LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
