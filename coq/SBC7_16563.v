(* SBC7_16563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16563_00 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16563_01 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16563_02 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LC_0RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RC_0LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16563_03 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LD0RC_1RE1LA_0RB0LG_0RC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0RD0LC_1LE1RA_0LB0RG_0LC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16563_04 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RE0LD_1LE---_1RB0LF_0LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0LE0RD_1RE---_1LB0RF_0RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16563_05 : ~halts (TM_from_str "1RB1LG_1LC1LF_0RE1LD_1RC1LE_1LA0RF_1LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_0LE1RD_1LC1RE_1RA0LF_1RD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16563_06 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LE0LD_0RB1LE_0LF0LC_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1RE0RD_0LB1RE_0RF0RC_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16563_07 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LE1LD_1LE0RE_0LF0LC_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1RE1RD_1RE0LE_0RF0RC_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16563_08 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RE0LD_0RB---_1LB0RC_1LG0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1LE0RD_0LB---_1RB0LC_1RG0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16563_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RE1LD_1RE---_1LB0RC_1LG0LA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1LE1RD_1LE---_1RB0LC_1RG0RA_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16563_10 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RG0LD_1LE---_1RB0LF_0LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1LG0RD_1RE---_1LB0RF_0RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16563_11 : ~halts (TM_from_str "1RB1LG_1LC1LG_1RG0LD_1LE---_1RF0LF_0LC0RA_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RG_1LG0RD_1RE---_1LF0RF_0RC0LA_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_16563_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RF0LD_0LE0RC_1LA0LF_---1RB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LF0RD_0RE0LC_1RA0RF_---1LB_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16563_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE1RD_0LA0RB_1LD1LF_1RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE1LD_0RA0LB_1RD1RF_1LA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16563_14 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE0LD_0RB0LF_1RD0LA_0LE0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE0RD_0LB0RF_1LD0RA_0RE0LG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
