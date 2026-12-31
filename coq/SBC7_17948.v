(* SBC7_17948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17948_00 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RF1LD_1LE0RB_0LC0LB_0RD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RG_1LF1RD_1RE0LB_0RC0RB_0LD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17948_01 : ~halts (TM_from_str "1RB0LC_0LC0RC_0LF1RD_0RE0LA_1LC1LG_1RD1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17948_02 : ~halts (TM_from_str "1RB0LC_0LC0RC_1LF0RD_0RE0LG_0LF1LA_1LA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LC_1RF0LD_0LE0RG_0RF1RA_1RA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17948_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1RE---_0RA0RF_1RG0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17948_04 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LG1LD_0RB---_0RF0LA_1LC0RC_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RG1RD_0LB---_0LF0RA_1RC0LC_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17948_05 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RF1LD_1LE0RB_1RF0LG_0RD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LF_1LF1RD_1RE0LB_1LF0RG_0LD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17948_06 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17948_07 : ~halts (TM_from_str "1RB0LC_0RC---_0LD0RG_1RE1LF_0RF0LA_1LG1LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD0LG_1LE1RF_0LF0RA_1RG1RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17948_08 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RE_1RE1LF_0RF0LA_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD1LE_1LE1RF_0LF0RA_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17948_09 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RE_1RE1LF_0RF0LA_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_0RD1LE_1LE1RF_0LF0RA_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17948_10 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1RC_1LE0RF_0LA0LF_0RG1RE_1LG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17948_11 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LE_0RE1LA_1LF0RG_0LC0LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RE_0LE1RA_1RF0LG_0RC0RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17948_12 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD0RF_1LE---_0LA0LD_1LG0RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD0LF_1RE---_0RA0RD_1RG0LA_1LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17948_13 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE---_0LA0LD_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD0LF_1RE---_0RA0RD_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17948_14 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RB_0LE0LB_1RF1LC_0RC1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LB_0RE0RB_1LF1RC_0LC1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
