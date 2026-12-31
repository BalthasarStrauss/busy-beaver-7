(* SBC7_9403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9403_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RA_0LA0RD_0LF0RE_0LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9403_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RA_0LA0RE_0LF0RD_0LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA---_0LF0LF_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA---_0RF0RF_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA---_0LF0RA_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA---_0RF0LA_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA---_0LF0RB_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA---_0RF0LB_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA---_0LF0RC_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA---_0RF0LC_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_06 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA---_1RA0LF_1LC0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA---_1LA0RF_1RC0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9403_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0LG_0LF1LD_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0RG_0RF1RD_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0LG_0LF1LD_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0RG_0RF1RD_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9403_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0LG_0LF1LD_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0RG_0RF1RD_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9403_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0LG_0LF1LD_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0RG_0RF1RD_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9403_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0LG_0LF1LD_1RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0RG_0RF1RD_1LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9403_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RC_0LF1LD_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LC_0RF1RD_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9403_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RC_0LF1LD_1LG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LC_0RF1RD_1RG0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9403_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_0LA0RF_0LF0LG_1LC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_0RA0LF_0RF0RG_1RC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
