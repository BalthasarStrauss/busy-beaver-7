(* SBC7_18653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18653_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RG_1LA---_1LB1RF_0RA0RB_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18653_01 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RF_0LA---_1RE1LA_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18653_02 : ~halts (TM_from_str "1RB0LE_1RC1LB_1RD1RG_1LA0RG_1LD1LF_---1RD_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18653_03 : ~halts (TM_from_str "1RB0LE_1RC1LC_1RD1RD_1LA0RF_0LA1RD_1RG0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E D C [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LF_1LE0RE_0LB0LF_0RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RF_1RE0LE_0RB0RF_0LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_05 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0LG_1LE0RE_0LB0LF_0RB---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0RG_1RE0LE_0RB0RF_0LB---_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_06 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0RE_1LE1LF_0LB1RG_0RC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0LE_1RE1RF_0RB1LG_0LC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0RF_1LE0RE_0LB0LF_0RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0LF_1RE0LE_0RB0RF_0LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_08 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD0RG_1LE0RE_0LB0LF_0RB---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD0LG_1RE0LE_0RB0RF_0LB---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_09 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1LF_1LE0RE_0LB0LF_0RB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1RF_1RE0LE_0RB0RF_0LB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_10 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1LG_1LE0RF_0LB0RG_0LB0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1RG_1RE0LF_0RB0LG_0RB0LF_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1RF_1LE0RE_0LB0LF_0RB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1LF_1RE0LE_0RB0RF_0LB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1RG_1LE0RE_0LB0LF_0RB0LA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1LG_1RE0LE_0RB0RF_0LB0RA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD1RG_1LE0RE_0LB1LF_0RC---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD1LG_1RE0LE_0RB1RF_0LC---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18653_14 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LB0RE_0RE1RA_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
