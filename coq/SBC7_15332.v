(* SBC7_15332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RG_1LG1RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LG_1RG1LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_01 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_0RF1RG_1LG1RB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_0LF1LG_1RG1LB_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15332_02 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF0RF_1LC0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF0LF_1RC0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15332_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB---_1RF1RB_1LC0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB---_1LF1LB_1RC0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_04 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB1LC_1RF0RG_1LD1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB1RC_1LF0LG_1RD1RB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_05 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB1LC_1RF0RG_1LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB1RC_1LF0LG_1RD1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_06 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB1LC_1RF1RB_1LD1RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB1RC_1LF1LB_1RD1LG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_07 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_0RB1LF_0RF1RD_1LG1RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_0LB1RF_0LF1LD_1RG1LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_08 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_0RF0RG_1LG1RB_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_0LF0LG_1RG1LB_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15332_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_0RF1LE_1LG1RB_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_0LF1RE_1RG1LB_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15332_10 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_0RF1LE_1LG1RB_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_0LF1RE_1RG1LB_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_11 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_0RF1LE_1LG1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_0LF1RE_1RG1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_0RF1LE_1LG1RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_0LF1RE_1RG1LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_13 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_0RF1RG_1LG1RB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_0LF1LG_1RG1LB_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15332_14 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA0LD_1LA---_1RF0LG_1LG1LB_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_1RA0RD_1RA---_1LF0RG_1RG1RB_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
