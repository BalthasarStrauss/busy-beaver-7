(* SBC7_9435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LG_0LF0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RG_0RF0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LG_0LF0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RG_0RF0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LG_0LF0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RG_0RF0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9435_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LB1LG_0LF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RB1RG_0RF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LF0LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RF0RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LF1LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RF1RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RD_0LF1LG_1LA0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LD_0RF1RG_1RA0RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9435_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RE_0LF0LG_1LB1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LE_0RF0RG_1RB1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB0RC_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB0LC_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LB_0LG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RB_0RG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LB_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RB_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LD_0LG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RD_0RG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_12 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LD_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RD_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LD_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RD_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9435_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA0RF_0LB1LF_0LG---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA0LF_0RB1RF_0RG---_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
