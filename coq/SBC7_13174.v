(* SBC7_13174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_13174_00 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD---_1LD0LE_1RA1LF_1LG0LE_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD---_1RD0RE_1LA1RF_1RG0RE_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13174_01 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RD_0LB1RE_0RC0LD_0LE1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RE1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13174_02 : ~halts (TM_from_str "1RB0LB_0LC---_0LG1LD_0RE1LA_1LC0RF_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0RG1RD_0LE1RA_1RC0LF_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13174_03 : ~halts (TM_from_str "1RB0LB_0LC---_0LG1RD_0RE1LA_1LF0RC_0LG1LD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0RG1LD_0LE1RA_1RF0LC_0RG1RD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13174_04 : ~halts (TM_from_str "1RB0LB_0LC---_0RD1RD_0LE1RG_1RG1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_0LD1LD_0RE1LG_1LG1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13174_05 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1LD_1LE0RE_0LC1RG_1RF1RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RF1RD_1RE0LE_0RC1LG_1LF1LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13174_06 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_0LE0LA_1LC0RC_1LE1RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_0RE0RA_1RC0LC_1RE1LG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13174_07 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_0LE0LA_1LC0RC_1LG1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_0RE0RA_1RC0LC_1RG1LG_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13174_08 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_0LE0LA_1LF0RC_1LG1RE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_0RE0RA_1RF0LC_1RG1LE_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13174_09 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD0RG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD0LG_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13174_10 : ~halts (TM_from_str "1RB0LB_0LC0LF_0RD1RD_0RE---_0LF1RA_1RG0RC_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13174_11 : ~halts (TM_from_str "1RB0LB_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13174_12 : ~halts (TM_from_str "1RB0LB_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA0LA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13174_13 : ~halts (TM_from_str "1RB0LB_0LC0LG_1LF0RD_1RE---_1RC1RA_1RE0RB_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1RF0LD_1LE---_1LC1LA_1LE0LB_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13174_14 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RF1RD_0LD1LE_1LB0RB_0RE0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LF1LD_0RD1RE_1RB0LB_0LE0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
