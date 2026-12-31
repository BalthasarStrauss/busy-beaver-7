(* SBC7_20124.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20124) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20124_00 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LF0RD_1LA0LE_0RB0RG_1RE0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20124_01 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LF0RD_1LA0LE_0RB1RG_1RE0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20124_02 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG0LB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20124_03 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG0RB_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20124_04 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LA0LD_1RE0LA_0RB---_0RG0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20124_05 : ~halts (TM_from_str "1RB1RC_1LC1RG_---1LD_1LE1LA_1LF0RF_0RA0LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_---1RD_1RE1RA_1RF0LF_0LA0RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20124_06 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RA---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LA---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20124_07 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RA---_0LG0LB_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LA---_0RG0RB_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20124_08 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20124_09 : ~halts (TM_from_str "1RB1RC_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20124_10 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RD0LC_1LE1RF_0LB0RC_1RA0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20124_11 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_0RD1LE_0LB0RF_1RA1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20124_12 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC1LE_0LB0RF_1RA1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20124_13 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RA0RF_0LC0RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20124_14 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_0LA1LD_0RA0RF_0LC0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
