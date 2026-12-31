(* SBC7_19167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19167_00 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RB_0LG1LE_1LF1LA_0LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19167_01 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RG_1RA0LE_1RA1LC_1RD1RE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19167_02 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD0RG_1RA0LE_1RA1LC_1RD1RE_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19167_03 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD1RG_1RA0LE_1RA1LC_1RD1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19167_04 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LE_0LE1LD_1RA0LF_1RG0LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RE_0RE1RD_1LA0RF_1LG0RA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=001100 d1a=001 *)
Lemma sbc7_19167_05 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1LE0LD_0LF0LB_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RF_1RE0RD_0RF0RB_1LG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [0;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=001100 d1a=001 *)
Lemma sbc7_19167_06 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1LE0LD_1RB0LB_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RF_1RE0RD_1LB0RB_1LG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [0;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19167_07 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1LE0RB_0LF0LB_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RF_1RE0LB_0RF0RB_1LG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19167_08 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1LE0RB_1RB0LB_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RF_1RE0LB_1LB0RB_1LG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19167_09 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1LE1LD_0LF0LB_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RF_1RE1RD_0RF0RB_1LG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19167_10 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0LF_1LE1LD_1RB0LB_1RG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0RF_1RE1RD_1LB0RB_1LG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_19167_11 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0RA_1LE0LD_1LB1LG_0LE1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD0LA_1RE0RD_1RB1RG_0RE1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19167_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_0LD0RA_1LA1RE_1LB0LE_0RG0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19167_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_0RD1LA_1LE0RE_0LB0LF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_0LD1RA_1RE0LE_0RB0RF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19167_14 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD---_1LG0LE_0RD1LF_1RA0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD---_1RG0RE_0LD1RF_1LA0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.
