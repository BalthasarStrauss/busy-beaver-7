(* SBC7_7651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_00 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RC0RF_0LD1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LC0LF_0RD1RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_01 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RC0RF_0LD1RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LC0LF_0RD1LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_02 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RF0RB_0LD0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LF0LB_0RD0LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_03 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RF0RB_0LD1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LF0LB_0RD1RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_04 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RF0RB_0LD1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LF0LB_0RD1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_05 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RF0RE_0LD0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LF0LE_0RD0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7651_06 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RF0RE_0LD1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LF0LE_0RD1RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_07 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_0RF1LE_0LD0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_0LF1RE_0RD0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_08 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_1RA0LF_0RB0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_1LA0RF_0LB0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_09 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_1RC0LF_0RB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_1LC0RF_0LB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_10 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_1RC0LF_0RB0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_1LC0RF_0LB0RD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7651_11 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA0RG_1RE0LF_0RB0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA0LG_1LE0RF_0LB0RD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7651_12 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1LF_---0LF_0RG0LD_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1RF_---0RF_0LG0RD_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7651_13 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1LF_0LD0RC_0RF0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1RF_0RD0LC_0LF0LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7651_14 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RB_0LA1LF_0LD0RC_0RG0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LB_0RA1RF_0RD0LC_0LG0RE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
