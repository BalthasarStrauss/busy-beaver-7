(* SBC7_19021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19021_00 : ~halts (TM_from_str "1RB0RE_1LB1RC_1LD1LC_1RA0LF_0RD1RA_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RB1LC_1RD1RC_1LA0RF_0LD1LA_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19021_01 : ~halts (TM_from_str "1RB0RE_1LB1RC_1LF1RD_1RE0LE_0RC0RG_0LD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19021_02 : ~halts (TM_from_str "1RB0RE_1LC---_0LA0RD_1RC1LD_1LE0LF_1LG1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RA0LD_1LC1RD_1RE0RF_1RG1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_19021_03 : ~halts (TM_from_str "1RB0RE_1LC---_0LF0LD_0RE1LB_0LF1RG_1LD0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0RF0RD_0LE1RB_0RF1LG_1RD0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D C [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19021_04 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LC_1LE1RF_0LF0RG_1RG0LC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19021_05 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RA0LG_1LG0RC_1LE0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LF1RD_1LA0RG_1RG0LC_1RE0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19021_06 : ~halts (TM_from_str "1RB0RE_1LC---_0RG1LD_1LE1LA_0LF0LD_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LG1RD_1RE1RA_0RF0RD_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19021_07 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0RD0LE_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0LD0RE_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19021_08 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0RD0LE_0LC1LG_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0LD0RE_0RC1RG_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19021_09 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LF_0RD1RA_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RF_0LD1LA_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19021_10 : ~halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RA0LG_0RF0LE_1RA0LC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RD1RC_1LA0RG_0LF0RE_1LA0RC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19021_11 : ~halts (TM_from_str "1RB0RE_1LC---_1LF0LD_1LE1LC_1RA0RF_0LG0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RF0RD_1RE1RC_1LA0LF_0RG0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19021_12 : ~halts (TM_from_str "1RB0RE_1LC---_1LF0LD_1LE1LC_1RA0RF_1LG0LC_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RF0RD_1RE1RC_1LA0LF_1RG0RC_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19021_13 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_0LE0RE_0LF1RF_1LC0RA_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RG1RD_0RE0LE_0RF1LF_1RC0LA_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19021_14 : ~halts (TM_from_str "1RB0RE_1LC---_1LG1LD_0LE0RE_0LF1RF_1LC0RA_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RG1RD_0RE0LE_0RF1LF_1RC0LA_1LE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
