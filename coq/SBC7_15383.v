(* SBC7_15383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15383_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_0RD1LB_1LF0RE_1RD1LE_---1LG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_0LD1RB_1RF0LE_1LD1RE_---1RG_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15383_01 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE0RF_1RF0LB_0RC1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE0LF_1LF0RB_0LC1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15383_02 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE0RF_1RF0LB_0RC1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE0LF_1LF0RB_0LC1LC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15383_03 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE0RF_1RF0LB_0RC1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE0LF_1LF0RB_0LC1LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15383_04 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE0RF_1RF0LB_0RC1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE0LF_1LF0RB_0LC1LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B C [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15383_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE1RF_1RF0RB_0RC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE1LF_1LF0LB_0LC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15383_06 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0RD_0LE1RF_1RF0RG_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD0LD_0RE1LF_1LF0LG_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15383_07 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LE_1LE---_0RF1LB_0RC1RF_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RE_1RE---_0LF1RB_0LC1LF_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15383_08 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1LF0RE_0RC1LC_1LC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0RB_1RF0LE_0LC1RC_1RC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15383_09 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1LF0RE_0RC1LC_1LC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD0RB_1RF0LE_0LC1RC_1RC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15383_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD0LB_1RF0RE_0RD0LA_1LC0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15383_11 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LD_0LF0RE_0RF---_1LB0RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RD_0RF0LE_0LF---_1RB0LA_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15383_12 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LD_0LF0RE_0RF---_1LB0RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RD_0RF0LE_0LF---_1RB0LA_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A F [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15383_13 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LF_0RE0RD_1LB0RA_0LE---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RF_0LE0LD_1RB0LA_0RE---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A E [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15383_14 : ~halts (TM_from_str "1RB1LC_0LA0LG_1RD1LF_0RE0RD_1LB0RA_0LE---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RG_1LD1RF_0LE0LD_1RB0LA_0RE---_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A E [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.
