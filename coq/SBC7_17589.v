(* SBC7_17589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17589_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD0RG_0LB0LB_1LD0RF_1RE1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD0LG_0RB0RB_1RD0LF_1LE1LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17589_01 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD0LE_1RC---_0LB1RF_0RG1RG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD0RE_1LC---_0RB1LF_0LG1LG_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17589_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_1LB1LC_1RF1LF_0LG0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_1RB1RC_1LF1RF_0RG0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17589_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LC_1RB1LF_0RD0RA_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RC_1LB1RF_0LD0LA_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17589_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RF_0LE0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LF_0RE0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17589_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1RB1LF_0RD0RA_0LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1LB1RF_0LD0LA_0RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17589_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RE_1RB1LF_0RD1RG_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1LE_1LB1RF_0LD1LG_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17589_07 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE0RG_1RB0LF_1LA---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE0LG_1LB0RF_1RA---_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17589_08 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE1LG_1RB0LF_1LA---_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE1RG_1LB0RF_1RA---_1RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17589_09 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LG1LD_0LE---_1LF0RA_1LA1LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RG1RD_0RE---_1RF0LA_1RA1RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17589_10 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD0LB_1RD1LE_1LG0RF_0RB1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB1RA_0RD0RB_1LD1RE_1RG0LF_0LB1LE_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17589_11 : ~halts (TM_from_str "1RB0LC_1LC---_1RF1LD_1LE0RF_1LF0LC_0RG0LE_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LF1RD_1RE0LF_1RF0RC_0LG0RE_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17589_12 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RA1LD_0LC1LG_0LF1RF_1RC---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LA1RD_0RC1RG_0RF1LF_1LC---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17589_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0LG_1RB0LF_1LB---_0RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0RG_1LB0RF_1RB---_0LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17589_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0LG_1RB0LF_1LB---_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0RG_1LB0RF_1RB---_0LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
