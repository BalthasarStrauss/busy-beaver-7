(* SBC7_14444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_14444_00 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RB_1LE0RG_0LA0RF_---1LE_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E C [1] [0] [0;1;0] [0] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14444_01 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LD1LE_0LB0RE_1RF0LD_1LA1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RG_0RD1RE_0RB0LE_1LF0RD_1RA1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0011 d1a=- *)
Lemma sbc7_14444_02 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD1RF_0RG1LE_---0LA_1LD1RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD1LF_0LG1RE_---0RA_1RD1LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [1] [0] [0;0;1;0] [0;0;1;1] [1;1;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14444_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0LE_1LE---_1LF1RB_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0RE_1RE---_1RF1LB_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14444_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LB_1LD1LE_---1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1RB_1RD1RE_---1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14444_05 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LB_1LD1RE_---1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1RB_1RD1LE_---1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14444_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LB_1LE---_1LF---_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1RB_1RE---_1RF---_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14444_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1LE_1LE---_1LF0RA_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1RE_1RE---_1RF0LA_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14444_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RC_1LD1LE_---1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LC_1RD1RE_---1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14444_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LC1LD_1RB0LE_1LF0RA_0RA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RC1RD_1LB0RE_1RF0LA_0LA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14444_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LC1LD_1RB0LE_1LF0RD_0RA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RC1RD_1LB0RE_1RF0LD_0LA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14444_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LC1LD_1RE0LE_1LF0RA_0RA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RC1RD_1LE0RE_1RF0LA_0LA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14444_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LE_1RF0LE_1RE1LC_1RG0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14444_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_1LF0LE_0RC1RD_0LA0LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_1RF0RE_0LC1LD_0RA0RC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14444_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_0RE0LC_1LF0LE_0LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
