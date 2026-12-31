(* SBC7_19773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19773_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_1LE0LD_0LF0LG_1RA0RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_1RE0RD_0RF0RG_1LA0LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19773_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_1LE0LD_0LF0LG_1RA1RA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_1RE0RD_0RF0RG_1LA1LA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19773_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_1LE0LD_0LF0LG_1RA1RA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_1RE0RD_0RF0RG_1LA1LA_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19773_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RA1LF_0LC1LA_0RC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LA1RF_0RC1RA_0LC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19773_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RA1LG_0LC1LA_0RC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LA1RG_0RC1RA_0LC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19773_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RA1LG_0LC1LA_0RC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LA1RG_0RC1RA_0LC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19773_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RA1LG_0LC1LA_0RC1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LA1RG_0RC1RA_0LC1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19773_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD0LG_0LA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD0RG_0RA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD0LG_0LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD0RG_0RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LB_0LG1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RB_0RG1RF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LB_0LG1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RB_0RG1RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LB_1LG1LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RB_1RG1RF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1RD_0RB0LC_0LD1LF_0LG1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1LD_0LB0RC_0RD1RF_0RG1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA0LD_1LE0RG_1RB0LF_0LC1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LA0RD_1RE0LG_1LB0RF_0RC1RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19773_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RA1LD_1RE---_0LG0LF_0LC1LE_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_0LA1RD_1LE---_0RG0RF_0RC1RE_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
