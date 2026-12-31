(* SBC7_15824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC1RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC1LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_01 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE0RG_0LB---_0LC1RA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE0LG_0RB---_0RC1LA_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_02 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LE_1LE1LG_0LB0RG_0LC1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RE_1RE1RG_0RB0LG_0RC1LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_03 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB0RE_0LC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB0LE_0RC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_04 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB0RG_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB0LG_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_05 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB0RG_0LC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB0LG_0RC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_06 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RE_0LB1LC_0LC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LE_0RB1RC_0RC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15824_07 : ~halts (TM_from_str "1RB1LD_1RC1LF_0RD0LG_1LE0RG_0LB---_0LC0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_0LD0RG_1RE0LG_0RB---_0RC0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15824_08 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA---_1LG1LE_1RF0LG_1RB0RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA---_1RG1RE_1LF0RG_1LB0LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15824_09 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RE_0RE1RC_0RG0LC_---1RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15824_10 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RE_0RE1RC_0RG0LC_---1RG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15824_11 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RE_1LB0LE_1RC1LB_0LG0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LE_1RB0RE_1LC1RB_0RG0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15824_12 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA1LG_0LE0RA_1LC0RF_0LD1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA1RG_0RE0LA_1RC0LF_0RD1LF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15824_13 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LD0RA_0LG0RE_0LD0RF_0RC1RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15824_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LD1LF_0LA1RE_0RG0RC_---0RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
