(* SBC7_19351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19351_00 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RG0RD_1RE---_1LF1RC_1LA0LF_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_0LG0LD_1LE---_1RF1LC_1RA0RF_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19351_01 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RG0RD_1RE---_1LF1RC_1LA0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_0LG0LD_1LE---_1RF1LC_1RA0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19351_02 : ~halts (TM_from_str "1RB1LB_0LC0LE_1RG0LD_1LA0LC_1LC1LF_1RE0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RE_1LG0RD_1RA0RC_1RC1RF_1LE0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19351_03 : ~halts (TM_from_str "1RB1LB_0LC0LF_0RE0RD_0LC---_1RF1LB_1LG1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_0LE0LD_0RC---_1LF1RB_1RG1LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19351_04 : ~halts (TM_from_str "1RB1LB_0LC0LF_0RE0RD_0LC---_1RF1LD_1LG1RC_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_0LE0LD_0RC---_1LF1RD_1RG1LC_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_05 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB0RG_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_06 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1RC1LD_0LA1LF_1LB0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1LC1RD_0RA1RF_1RB0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_07 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1RC1LD_0LG1LF_1LB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1LC1RD_0RG1RF_1RB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_08 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1RC1LD_1LG1LF_1LB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1LC1RD_1RG1RF_1RB0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_09 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1RC1LD_1LG1LF_1LB0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1LC1RD_1RG1RF_1RB0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19351_10 : ~halts (TM_from_str "1RB1LB_0LC0LG_0RD1RC_1RE---_1LF1LC_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_0LD1LC_1LE---_1RF1RC_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19351_11 : ~halts (TM_from_str "1RB1LB_0LC0LG_0RD1RC_1RE---_1LF1RC_0LA0LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_0LD1LC_1LE---_1RF1LC_0RA0RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19351_12 : ~halts (TM_from_str "1RB1LB_0LC0LG_0RD1RC_1RE---_1LF1RC_0LA0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_0LD1LC_1LE---_1RF1LC_0RA0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_13 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_1RC1LD_1RC1LF_1LB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE0LD_1LC1RD_1LC1RF_1RB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19351_14 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_1RC1LE_1RC1LF_1LB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE0LD_1LC1RE_1LC1RF_1RB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
