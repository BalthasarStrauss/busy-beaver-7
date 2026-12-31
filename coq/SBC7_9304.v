(* SBC7_9304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_00 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1LD_0RC0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1RD_0LC0RD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_01 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1LF_0RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1RF_0LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_02 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1LF_0RC0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1RF_0LC0RD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1LF_0RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1RF_0LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1LF_0RC0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1RF_0LC0RD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_05 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1RB_0RC0LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1LB_0LC0RD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1RB_0RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1LB_0LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_07 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1RB_0RC0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1LB_0LC0RD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_08 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1RB_0RC0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1LB_0LC0RD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_09 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_0LF1RG_0RC0LD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_0RF1LG_0LC0RD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9304_10 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_1LF---_1LC0LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_1RF---_1RC0RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9304_11 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA0RG_1RA0LF_1LC0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA0LG_1LA0RF_1RC0RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9304_12 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA1RA_0LF0LG_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA1LA_0RF0RG_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9304_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA1RA_0LF0RC_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA1LA_0RF0LC_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9304_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1RB_0LA1RD_0LF0LG_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1LB_0RA1LD_0RF0RG_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
