(* SBC7_15371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15371_00 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LG_1LF1LE_0LC0LD_1RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0RG_1RF1RE_0RC0RD_1LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15371_01 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD1RF_0LD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15371_02 : ~halts (TM_from_str "1RB1LB_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15371_03 : ~halts (TM_from_str "1RB1LB_1RC1LA_1RD0RE_0LA0RF_1RC0LD_1RG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [1] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15371_04 : ~halts (TM_from_str "1RB1LB_1RC1LA_1RD0RE_0LA0RF_1RC0LD_1RG1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [1] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15371_05 : ~halts (TM_from_str "1RB1LB_1RC1LA_1RD0RE_0LA0RF_1RC0LD_1RG1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D C [1] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_15371_06 : ~halts (TM_from_str "1RB1LB_1RC1LD_0RD0LC_0LE0RG_1LF---_1LC1LA_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_0LD0RC_0RE0LG_1RF---_1RC1RA_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C B [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15371_07 : ~halts (TM_from_str "1RB1LB_1RC1LD_0RD0LG_1LE0RF_0LB0RA_0LB1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_0LD0RG_1RE0LF_0RB0LA_0RB1RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15371_08 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA0RA_1LE0LF_0LC0LD_0RB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA0LA_1RE0RF_0RC0RD_0LB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15371_09 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA0RA_1LE0LF_0LC0LD_0RB1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RA0LA_1RE0RF_0RC0RD_0LB1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_15371_10 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LA1RE_0RA0LB_1RG0RF_---0RC_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D E C [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_15371_11 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C B [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15371_12 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_15371_13 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RA_1LE0LD_0LA0LF_0LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0LA_1RE0RD_0RA0RF_0RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15371_14 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD1RE_0RA1LD_1RF0RC_0RG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
