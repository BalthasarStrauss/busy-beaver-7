(* SBC7_14311.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14311) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14311_00 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_01 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE1RF_0LC1RD_0RD1LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE1LF_0RC1LD_0LD1RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_02 : ~halts (TM_from_str "1RB0LG_0LC---_1RF1LD_1LE1RF_0LC1RE_0RD1LA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_1LF1RD_1RE1LF_0RC1LE_0LD1RA_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_03 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RD1LC_1LE0RE_0LF1RB_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_0LD1RC_1RE0LE_0RF1LB_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_04 : ~halts (TM_from_str "1RB0LG_0LC0LA_0RF0RD_0LE1RB_1RC1LF_1LD0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RA_0LF0LD_0RE1LB_1LC1RF_1RD0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14311_05 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RE0RD_1LB0RF_1RD0RG_1RE1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_06 : ~halts (TM_from_str "1RB0LG_0LC0LC_0LA0RD_1RE1RF_0LD0RF_1LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RC_0RA0LD_1LE1LF_0RD0LF_1RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_07 : ~halts (TM_from_str "1RB0LG_0LC0LC_1LA1RD_0LE1LB_0LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RC_1RA1LD_0RE1RB_0RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_08 : ~halts (TM_from_str "1RB0LG_0LC0LD_1LE0RD_0LE1LB_0RF1LA_1RC1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RD_1RE0LD_0RE1RB_0LF1RA_1LC1LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_09 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RD1RC_1LE1LA_0LF0RA_1LC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0LD1LC_1RE1RA_0RF0LA_1RC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_10 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RD1RC_1LE1LA_0LF0RA_1RB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0LD1LC_1RE1RA_0RF0LA_1LB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_11 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RD1RC_1LE1LA_0LF0RA_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0LD1LC_1RE1RA_0RF0LA_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14311_12 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RF1LD_0LE0LF_1LA0RC_1RE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_0LF1RD_0RE0RF_1RA0LC_1LE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_13 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LA0RD_0LE1LB_0RF0LA_1RC1LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RA0LD_0RE1RB_0LF0RA_1LC1RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14311_14 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LA1RD_0LE1LB_0LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RE_1RA1LD_0RE1RB_0RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
