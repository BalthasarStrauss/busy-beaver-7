(* SBC7_14180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14180_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0RD1LE_0LA---_0RC0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14180_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_1LE0LA_1RD1RD_1RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14180_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1LD1LE_1LC---_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RA_1RD1RE_1RC---_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14180_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1LE---_1LC1LE_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RA_1RE---_1RC1RE_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14180_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LA_1LE1LF_---1LC_1LA1LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RA_1RE1RF_---1RC_1RA1RG_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14180_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LF_0RE0LA_1LF1RA_0LC0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14180_06 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0LA_1LE0RC_1LF0LG_1LB0LE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0RA_1RE0LC_1RF0RG_1RB0RE_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14180_07 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0LA_1LE0RC_1LF1LG_1LB0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0RA_1RE0LC_1RF1RG_1RB0RE_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14180_08 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0LG_0LE1RD_1LA1LC_0RB---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0RG_0RE1LD_1RA1RC_0LB---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14180_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE0RB_0LG1LA_1LC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE0LB_0RG1RA_1RC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14180_10 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE0RB_1RB1LA_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE0LB_1LB1RA_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14180_11 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE0RB_1RB1LE_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE0LB_1LB1RE_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14180_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RD_0LE1RB_1RB1LC_0RF0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LD_0RE1LB_1LB1RC_0LF0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14180_13 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RE_1RC0RB_1RD1RG_1LD0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14180_14 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD0RG_0LE---_1LB1LA_1LC0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RA_1RD0LG_0RE---_1RB1RA_1RC0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
