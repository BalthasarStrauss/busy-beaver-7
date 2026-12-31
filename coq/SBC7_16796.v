(* SBC7_16796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_16796_00 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RA_0LF1LE_1RG0LF_1LB0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RC_1RD0LA_0RF1RE_1LG0RF_1RB0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16796_01 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RE_1RF1LA_0RF0LC_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16796_02 : ~halts (TM_from_str "1RB1RC_1RC1LC_1RD0LF_0RE---_1LA1RF_0RG1LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_16796_03 : ~halts (TM_from_str "1RB1RC_1RC1LC_1RD1RG_1LE0LG_---0LF_1LA1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RC_1LD1LG_1RE0RG_---0RF_1RA1RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16796_04 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LA0RD_1LE0RE_0LB0RF_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_1RA0LD_1RE0LE_0RB0LF_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16796_05 : ~halts (TM_from_str "1RB1RC_1RC1LD_1RD0RG_0LD0LE_0RF1LE_---0LG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16796_06 : ~halts (TM_from_str "1RB1RC_1RC1LE_0LD1RF_0RB1LD_0LA---_0RA0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=110 d1a=1 *)
Lemma sbc7_16796_07 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LA1RD_0RE1RA_1LF0RC_0LG1LB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;1;1] [1;1;0] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16796_08 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16796_09 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0RA_1LB1LA_0LD1LF_0RC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD0LA_1RB1RA_0RD1RF_0LC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16796_10 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0RA_1LG1LA_---1LF_1LG0LD_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD0LA_1RG1RA_---1RF_1RG0RD_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16796_11 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD1LF_0LF0LE_0LC1RE_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD1RF_0RF0RE_0RC1LE_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16796_12 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD---_1LE0RE_0LB1LC_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD---_1RE0LE_0RB1RC_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16796_13 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD---_1LE0RE_0LB1RC_0LG1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD---_1RE0LE_0RB1LC_0RG1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16796_14 : ~halts (TM_from_str "1RB1RC_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
