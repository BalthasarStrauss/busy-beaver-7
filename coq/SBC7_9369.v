(* SBC7_9369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9369_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA1RF_0LF0RB_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA1LF_0RF0LB_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA1RF_0LF1RB_0RC0LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA1LF_0RF1LB_0LC0RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9369_02 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA1RF_1RA0LB_0RC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA1LF_1LA0RB_0LC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9369_03 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_1LA1RB_1LF1LB_0LA0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_1RA1LB_1RF1RB_0RA0RF_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_04 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA0RD_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA0LD_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA0RD_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA0LD_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_06 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA0RF_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA0LF_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_07 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA0RF_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA0LF_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_08 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA1LB_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA1RB_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_09 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA1RB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA1LB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LD_0LA1RB_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RD_0RA1LB_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_11 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LF_0LA0RD_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RF_0RA0LD_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_12 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LF_0LA0RD_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RF_0RA0LD_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LF_0LA0RF_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RF_0RA0LF_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9369_14 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_0LA---_0LB1LF_0LA1RB_0RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_0RA---_0RB1RF_0RA1LB_0LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
