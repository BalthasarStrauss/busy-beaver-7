(* SBC7_17947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_17947_00 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD---_1LE1RB_1RB1LG_0RG1LF_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD---_1RE1LB_1LB1RG_0LG1RF_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17947_01 : ~halts (TM_from_str "1RB0LC_0LA0RF_0LD0RG_1RE1LF_0RF1LB_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LF_0RD0LG_1LE1RF_0LF1RB_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_02 : ~halts (TM_from_str "1RB0LC_0LA1LB_0LD0LG_1RE1LF_0RF0RB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RB_0RD0RG_1LE1RF_0LF0LB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_03 : ~halts (TM_from_str "1RB0LC_0LA1RB_0LD0LG_1RE1LF_0RF0LB_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LB_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_04 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LB_1LF0RE_0RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RB_1RF0LE_0LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_05 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD0RB_1RE1LA_0LD1LC_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_06 : ~halts (TM_from_str "1RB0LC_0LB0LC_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0RC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_07 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_08 : ~halts (TM_from_str "1RB0LC_0LB0RC_0LD1RE_1RE1LF_0RF0LA_1LC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_0RD1LE_1LE1RF_0LF0RA_1RC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17947_09 : ~halts (TM_from_str "1RB0LC_0LB0RC_1LD0RE_1LA0LE_0RF1LG_0LD1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB0LC_1RD0LE_1RA0RE_0LF1RG_0RD1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_10 : ~halts (TM_from_str "1RB0LC_0LB1LA_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0LD0LG_1RF1LE_1LC0RC_0RE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1LC_0RD0RG_1LF1RE_1RC0LC_0LE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17947_12 : ~halts (TM_from_str "1RB0LC_0LC---_0LE0LD_0RE---_1RF1LG_0RG0LA_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_0RE0RD_0LE---_1LF1RG_0LG0RA_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17947_13 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1LE0RG_1RF0LB_0RD1LA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF1RD_1RE0LG_1LF0RB_0LD1RA_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17947_14 : ~halts (TM_from_str "1RB0LC_0LC---_1RF1LD_1LE0RG_1RF0LB_0RD1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF1RD_1RE0LG_1LF0RB_0LD1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
