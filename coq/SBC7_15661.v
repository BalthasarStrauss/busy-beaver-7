(* SBC7_15661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15661_00 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LD1LE_0LF0RE_0RG0RC_0LA0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RE_1RD1RE_0RF0LE_0LG0LC_0RA0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15661_01 : ~halts (TM_from_str "1RB1LC_1RC1LE_1RD0RC_0LE0RG_0RF1RF_1LB0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15661_02 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD---_1LE0RE_0LB1LA_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD---_1RE0LE_0RB1RA_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_03 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_04 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_06 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC0RA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC0LA_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_07 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LE_1LE1RG_0LB---_0LC0RA_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RE_1RE1LG_0RB---_0RC0LA_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_08 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LG_1LE0RE_0LB0RE_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RG_1RE0LE_0RB0LE_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_09 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LG_1LE0RE_0LB0RG_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RG_1RE0LE_0RB0LG_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_10 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LG_1LE0RE_0LB1LA_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RG_1RE0LE_0RB1RA_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15661_11 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_1RC0RA_1RF0RC_0RG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15661_12 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_1RC0RA_1RF0RC_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_13 : ~halts (TM_from_str "1RB1LC_1RC1LG_0RD---_1LE1RG_0LF0RC_1RC1LA_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15661_14 : ~halts (TM_from_str "1RB1LC_1RC1LG_0RD0RC_1RE1RF_1LA---_1RA0LB_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
