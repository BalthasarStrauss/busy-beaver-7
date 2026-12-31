(* SBC7_19466.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19466) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19466_00 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RF_1RG0RC_---0LE_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LF_1LG0LC_---0RE_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19466_01 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0LD0RF_---1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0RD0LF_---1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19466_02 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RF_0LD0RC_---0LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LF_0RD0LC_---0RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19466_03 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1RF_0LG0RC_---0LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1LF_0RG0LC_---0RB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19466_04 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0RB0LE_0LF0RE_1LG1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0LB0RE_0RF0LE_1RG1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19466_05 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0RB0LE_0LF0RE_1LG1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0LB0RE_0RF0LE_1RG1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19466_06 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0LG0LF_0LB0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0RG0RF_0RB0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_07 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0LG0LF_0LB0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0RG0RF_0RB0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_08 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0LG0LF_1LD0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0RG0RF_1RD0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_09 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0LG0LF_1LD0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0RG0RF_1RD0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_10 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0RC0LF_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0LC0RF_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_11 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0RC0LF_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0LC0RF_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_12 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LB_0RC0LF_1LG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RB_0LC0RF_1RG0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_13 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LE_0RC0LF_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RE_0LC0RF_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19466_14 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LE_0RC0LF_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RE_0LC0RF_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
