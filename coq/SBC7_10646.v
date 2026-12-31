(* SBC7_10646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10646_00 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LC1LD_0LE1LB_1RA0LG_---0RE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RC1RD_0RE1RB_1LA0RG_---0LE_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10646_01 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LC1LD_0LE1LG_1RA0LF_1LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RC1RD_0RE1RG_1LA0RF_1RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10646_02 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LC1LD_0LE1LG_1RA0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RC1RD_0RE1RG_1LA0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10646_03 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LC1LD_0LE1LG_1RA0LF_1LD0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RC1RD_0RE1RG_1LA0RF_1RD0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10646_04 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RA_1LE---_0LG0RB_0LD0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LA_1RE---_0RG0LB_0RD0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10646_05 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RA_1LE---_0LG0RB_0LD0RA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LA_1RE---_0RG0LB_0RD0LA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10646_06 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RA_1LE---_0LG0RB_0LD1LB_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LA_1RE---_0RG0LB_0RD1RB_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10646_07 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RD_0LE1LG_0RF1LC_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LD_0RE1RG_0LF1RC_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10646_08 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RD_0LE1LG_1RF1LC_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LD_0RE1RG_1LF1RC_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10646_09 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RD_0LE1LG_1RF1LC_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LD_0RE1RG_1LF1RC_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10646_10 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD0RD_0LE1RB_1RF1LC_0LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD0LD_0RE1LB_1LF1RC_0RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10646_11 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1LE_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1RE_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10646_12 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10646_13 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RB_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RF_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10646_14 : ~halts (TM_from_str "1RB1RB_0RC0LF_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
