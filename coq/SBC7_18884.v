(* SBC7_18884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18884_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RE_1RA0LC_0RF0RB_0RA1LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18884_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RF_1RA1LE_0LC0LC_0RE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18884_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE1RG_0LA0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18884_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE1RG_0LF0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18884_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE1RG_1RD0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18884_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_1RE1RG_0LE0LF_0LB1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18884_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18884_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC1RF_0LB1LE_---0RA_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18884_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC1RF_0LB1LE_---0RA_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18884_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC1RF_0LB1LE_---1LB_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18884_10 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0LG_1LE0RF_0RF1LG_1RD1LF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0RG_1RE0LF_0LF1RG_1LD1RF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18884_11 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0LG_1LE0RF_1RD1LG_1RD1LE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0RG_1RE0LF_1LD1RG_1LD1RE_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18884_12 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0LG_1LE0RF_1RD1LG_1RD1LF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0RG_1RE0LF_1LD1RG_1LD1RF_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18884_13 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LG_0RF1LA_1LC1RD_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18884_14 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RE_1RE0LG_0RF1LA_1LC1RD_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
