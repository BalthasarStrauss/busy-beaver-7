(* SBC7_13542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13542_00 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LE0LD_0RB0RE_1RF1LA_0RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RE0RD_0LB0LE_1LF1RA_0LG---_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13542_01 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13542_02 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0LG0LF_1RC---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0RG0RF_1LC---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13542_03 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LC1LE_0RG0LF_1RC---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RC1RE_0LG0RF_1LC---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13542_04 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LG_1LA1LF_---1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RG_1RA1RF_---1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13542_05 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LG_1LA1LF_---1RC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RG_1RA1RF_---1LC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13542_06 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LG_1LF1LB_1RB---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RG_1RF1RB_1LB---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13542_07 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RA1LD_0LE1LG_1LF1LD_1RB---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0LA1RD_0RE1RG_1RF1RD_1LB---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=111011 d1=111111 d1a=- *)
Lemma sbc7_13542_08 : ~halts (TM_from_str "1RB0LC_1LC1RC_1RE1LD_1LB0LF_---1RA_1RF0RG_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_1LE1RD_1RB0RF_---1LA_1LF0LG_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [0] [1] [0;1;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001110 d1=010110 d1a=- *)
Lemma sbc7_13542_09 : ~halts (TM_from_str "1RB0LC_1LC1RC_1RF1RD_---1LE_0LG0LB_0RG0LD_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13542_10 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LD1RB_1LE1LF_0LG0LD_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RD1LB_1RE1RF_0RG0RD_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13542_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LD1RB_1LE1LF_0LG0LD_0LA0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RD1LB_1RE1RF_0RG0RD_0RA0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13542_12 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LD1RB_1LE1LG_0LG0LF_---1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RD1LB_1RE1RG_0RG0RF_---1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13542_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LD1RB_1LE1LG_0LG0LF_---1RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RD1LB_1RE1RG_0RG0RF_---1LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13542_14 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LG0LD_0RE1LE_0LF0RA_1RA0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
