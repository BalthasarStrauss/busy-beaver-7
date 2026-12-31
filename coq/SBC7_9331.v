(* SBC7_9331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9331_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LB1LD_0RG---_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RB1RD_0LG---_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9331_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LB1LD_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RB1RD_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9331_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LB1LD_0RG---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RB1RD_0LG---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9331_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LB1LD_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RB1RD_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9331_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LB1LG_0RF0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RB1RG_0LF0RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9331_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LB1LG_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RB1RG_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9331_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9331_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_0RB0LB_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_0LB0RB_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_9331_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_1RA0LB_0LG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_1LA0RB_0RG---_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_9331_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_1RA0LB_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_1LA0RB_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_9331_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_1RA0LB_0LG---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_1LA0RB_0RG---_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9331_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_1RB0LB_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_1LB0RB_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9331_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RD_1RB1LB_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LD_1LB1RB_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9331_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA0RF_1RB---_0RC0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA0LF_1LB---_0LC0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9331_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD0RD_0LA1LB_0LB0LF_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD0LD_0RA1RB_0RB0RF_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
