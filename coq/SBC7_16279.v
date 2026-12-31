(* SBC7_16279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RF1LD_1LE---_0LB0LG_1RB1LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LF1RD_1RE---_0RB0RG_1LB1RA_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RF1LD_1LE---_0LB0LG_1RB1LF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LF1RD_1RE---_0RB0RG_1LB1RF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16279_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE---_0LC0RA_0RG1LB_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE---_0RC0LA_0LG1RB_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16279_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE---_0LC0RF_0RG1LF_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE---_0RC0LF_0LG1RF_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16279_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_0RE0RF_0LC0LB_1RD0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_0LE0LF_0RC0RB_1LD0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_1RC---_0LB0LG_1RB1LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_1LC---_0RB0RG_1LB1RA_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_1RC---_0LB0LG_1RB1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_1LC---_0RB0RG_1LB1RA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_1RC---_0LB0LG_1RB1LF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0RD_1LC---_0RB0RG_1LB1RF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_16279_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0RD_0LE0RD_0LC0RE_1RA1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0LD_0RE0LD_0RC0LE_1LA1LG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16279_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0RD_1RG0LE_0LC0RE_1RC---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA0LD_1LG0RE_0RC0LE_1LC---_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1LD_1LE---_0LB0LG_1RB1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1RD_1RE---_0RB0RG_1LB1RA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16279_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1LD_1RC0LD_1RB0LG_---0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1RD_1LC0RD_1LB0RG_---0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16279_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1LD_1RC0LD_1RB0LG_---0RA_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1RD_1LC0RD_1LB0RG_---0LA_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16279_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LE1LD_0LC---_1RB0LF_1LG0RA_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RE1RD_0RC---_1LB0RF_1RG0LA_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16279_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LF1LD_1LE---_0LB0LG_1RB1LA_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1RF1RD_1RE---_0RB0RG_1LB1RA_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
