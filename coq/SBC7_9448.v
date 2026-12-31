(* SBC7_9448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9448_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_0LA1RF_1LD0RC_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_0RA1LF_1RD0LC_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_0LA1RG_1LD0RC_0LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_0RA1LG_1RD0LC_0RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9448_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_0LA1RG_1LF0RC_0LA0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_0RA1LG_1RF0LC_0RA0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RF_0LA0RA_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LF_0RA0LA_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA---_0LF0RB_0RC0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LG_0RA---_0RF0LB_0LC0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA---_0LF0RC_0RC0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LG_0RA---_0RF0LC_0LC0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA0RB_0LF---_1LC0LD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LG_0RA0LB_0RF---_1RC0RD_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9448_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA0RD_0LF---_1LC0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LG_0RA0LD_0RF---_1RC0RD_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_9448_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LD_1LA1RB_0LD1LF_0LG0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_9448_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD0LD_1LA1RB_0LD1LF_1LG0RB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9448_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RA_1RE---_0LA0LF_0RG0LF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9448_12 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RA_1RE---_0LA0LF_0RG1RE_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9448_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_0LA---_1LF0RC_0LA1LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_0RA---_1RF0LC_0RA1RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_9448_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_0LA0LF_1LD0LG_0LA1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_0RA0RF_1RD0RG_0RA1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
