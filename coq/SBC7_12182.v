(* SBC7_12182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12182_00 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12182_01 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD0LF_1LE0RF_0LA---_0LB1RC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD0RF_1RE0LF_0RA---_0RB1LC_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12182_02 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD0LF_1LE1LB_0LA---_0LB0RB_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD0RF_1RE1RB_0RA---_0RB0LB_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12182_03 : ~halts (TM_from_str "1RB1RF_1RC1LG_0RD0LF_1LE1RC_0LA---_0LB0RB_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_0LD0RF_1RE1LC_0RA---_0RB0LB_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12182_04 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0RA_1LE0LD_1RE0RF_1RC0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12182_05 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0RD_0LB1RE_0LA0LD_0RC---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD0LD_0RB1LE_0RA0RD_0LC---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_12182_06 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD1LE_1LB0LD_---1RA_1LA0RB_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD1RE_1RB0RD_---1LA_1RA0LB_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12182_07 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0RG_0LE0LE_1LA0LF_1LC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12182_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0RG_1LC0LE_1LA0LF_0LC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12182_09 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0RG_1LC0LE_1LA0LF_1LC1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12182_10 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RG_1LB0LE_0LD1LA_---0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12182_11 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RG_1LB0LE_0LD1LA_---1LC_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12182_12 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RG_1RB0LE_1LA1LC_0LD---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12182_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RG_1RB0LE_1LA1LC_0LD---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12182_14 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0RG_1RB0LE_1LD1LC_0LD---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
