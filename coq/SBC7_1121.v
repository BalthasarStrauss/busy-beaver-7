(* SBC7_1121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_1121_00 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RA_1LB1LG_---0LF_0LD1LB_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LA_1RB1RG_---0RF_0RD1RB_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1121_01 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RA_1LB1LG_---0LF_0LD1LB_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LA_1RB1RG_---0RF_0RD1RB_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=011001 d1a=011 *)
Lemma sbc7_1121_02 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RA_1LE---_0RB1RF_0LC1LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LA_1RE---_0LB1LF_0RC1RG_1RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_1121_03 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RA_1LE---_1LG0LF_1LE0RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LA_1RE---_1RG0RF_1RE0LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_1121_04 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD0LF_0RE0RF_1LB---_1LG0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD0RF_0LE0LF_1RB---_1RG0LA_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1121_05 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0LG_0LE0RA_1LF0RC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0RG_0RE0LA_1RF0LC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_1121_06 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0LG_0LE0RF_1LF0RC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0RG_0RE0LF_1RF0LC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_1121_07 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RA_1LE1RE_1LF0LD_1RC0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LA_1RE1LE_1RF0RD_1LC0RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_1121_08 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RD_0LE0LF_0RA1RC_1LC0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1121_09 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RA_0LE1LF_0RF0LD_1LB0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LA_0RE1RF_0LF0RD_1RB0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1121_10 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RB_0LE0RA_1LF0RC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LB_0RE0LA_1RF0LC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1121_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RB_0LE0RF_1LF0RC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LB_0RE0LF_1RF0LC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1121_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RB_1LE0RA_1LF1LE_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LB_1RE0LA_1RF1RE_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1121_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RB_1LE0RF_1LF1LE_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LB_1RE0LF_1RF1RE_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1121_14 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0RF_1LE1LC_1LG0LC_1RA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
