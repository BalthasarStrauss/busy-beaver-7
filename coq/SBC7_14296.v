(* SBC7_14296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_00 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RG_0RF0RA_0LG1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LG_0LF0LA_0RG1RG_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14296_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0LG---_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0RG---_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14296_02 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0LG---_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0RG---_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14296_03 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0RG---_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0LG---_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_04 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RF_0LB0LG_0LB1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14296_05 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RF_0LB0LG_0LB1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LF_0RB0RG_0RB1LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_06 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RF_0LB1LG_0LB1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LF_0RB1RG_0RB1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_07 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RF_0LB1RC_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LF_0RB1LC_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14296_08 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RB_1LE0RA_0LA---_0LG1LA_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14296_09 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RB_1LE0RG_0LA---_1RB1LA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14296_10 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RC_1LE1RA_0LB0LF_---1LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_11 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RF_1LE0RE_0LB1RC_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0LF_1RE0LE_0RB1LC_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14296_12 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0RG_0RE0LE_1LA---_1RB1RE_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_13 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1LA_1LE1RC_0LB1RE_0RC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD1RA_1RE1LC_0RB1LE_0LC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14296_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1RF_1LE0RE_0LB1RC_0LB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD1LF_1RE0LE_0RB1LC_0RB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
