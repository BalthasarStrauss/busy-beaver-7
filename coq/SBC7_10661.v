(* SBC7_10661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10661_00 : ~halts (TM_from_str "1RB1RB_0RC1LE_1LD1RF_1LB0RA_0LF1LG_0LD0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RE_1RD1LF_1RB0LA_0RF1RG_0RD0RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10661_01 : ~halts (TM_from_str "1RB1RB_0RC1LE_1LD1RF_1LB0RC_0LF1LG_0RA0LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RE_1RD1LF_1RB0LC_0RF1RG_0LA0RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10661_02 : ~halts (TM_from_str "1RB1RB_0RC1LE_1LD1RF_1RB0LB_0LD0RB_0RE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10661_03 : ~halts (TM_from_str "1RB1RB_0RC1LE_1RD0RD_0LB1RE_0LF0RF_1LD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10661_04 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LC1LD_0LE1LB_1RA0LG_---1RE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RC1RD_0RE1RB_1LA0RG_---1LE_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10661_05 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD0LF_0LE0LD_1RF1LC_0RA0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD0RF_0RE0RD_1LF1RC_0LA0LG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10661_06 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1LA_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1RA_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10661_07 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1LA_0LE0RG_1RB1LC_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1RA_0RE0LG_1LB1RC_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10661_08 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1LE_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1RE_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10661_09 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10661_10 : ~halts (TM_from_str "1RB1RB_0RC1LF_1LD1RB_0LE0RG_1RB1LC_0LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RF_1RD1LB_0RE0LG_1LB1RC_0RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10661_11 : ~halts (TM_from_str "1RB1RB_0RC1LG_1RD0LG_0LE1RD_1RB1LF_1LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1RG_1LD0RG_0RE1LD_1LB1RF_1RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10661_12 : ~halts (TM_from_str "1RB1RB_0RC1LG_1RD0RB_1RE1RA_0LF0LB_1RB1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10661_13 : ~halts (TM_from_str "1RB1RB_0RC1LG_1RD0RB_1RE1RF_0LF0LB_1RB1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10661_14 : ~halts (TM_from_str "1RB1RB_0RC1RB_1LC1LD_0LE0LG_0LF0RF_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LB_1RC1RD_0RE0RG_0RF0LF_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
