(* SBC7_9633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9633_00 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RG_1LB1RE_0RC0LF_0LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9633_01 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RG_1LE1RE_0RC0LF_0LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_02 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD---_1RF1LA_0LF0LG_1LD0RD_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD---_1LF1RA_0RF0RG_1RD0LD_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9633_03 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0LE_---1LA_1LF0RA_0LA0LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0RE_---1RA_1RF0LA_0RA0RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_0LA1LA_0LC0LF_0LG0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_0RA1RA_0RC0RF_0RG0RA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_05 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_0LA1LA_0LC0LF_1LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_0RA1RA_0RC0RF_1RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_06 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_0LF1LA_0LC0LG_1RB---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LA_0RF1RA_0RC0RG_1LB---_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9633_07 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_0LG0LA_1RE0LF_1RA1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_9633_08 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_1LG0LA_1RE0LF_1RA1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_09 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RD_0LF1LA_0LC0LG_0RB---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LD_0RF1RA_0RC0RG_0LB---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9633_10 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RD_1RC1LA_0LC0LF_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LD_1LC1RA_0RC0RF_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9633_11 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RD_1RC1LA_0LC0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LD_1LC1RA_0RC0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9633_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_0LA0LA_1LC0LG_1LA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_0RA0RA_1RC0RG_1RA0LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_13 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_0LA1LA_0LC0LG_0RD---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_0RA1RA_0RC0RG_0LD---_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9633_14 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_0LA1LA_0LC0LG_1RB---_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_0RA1RA_0RC0RG_1LB---_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
