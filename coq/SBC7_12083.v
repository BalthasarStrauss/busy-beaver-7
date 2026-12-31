(* SBC7_12083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12083_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12083_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12083_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE---_1RF1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE---_1LF1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12083_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LB_1RA0LC_0LG0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RB_1LA0RC_0RG0RA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12083_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LB_1RA0LC_0LG0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RB_1LA0RC_0RG0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12083_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LB_1RA0LC_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RB_1LA0RC_1RA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12083_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LD_1LF1LC_0LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RD_1RF1RC_0RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12083_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LD_1LF1LC_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RD_1RF1RC_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12083_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE0LG_1RF1LF_0LD0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE0RG_1LF1RF_0RD0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12083_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE1LB_1RA0LC_0LG0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE1RB_1LA0RC_0RG0RA_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12083_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE1LB_1RA0LC_0LG0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE1RB_1LA0RC_0RG0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_12083_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LD1LD_1LE1LB_1RA0LC_1LA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RD1RD_1RE1RB_1LA0RC_1RA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_12083_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LE0LD_1LE---_1RF1LB_0RG0LE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RE0RD_1RE---_1LF1RB_0LG0RE_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12083_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LF1LD_1LE0LD_1LF1LG_0LG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RF1RD_1RE0RD_1RF1RG_0RG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12083_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA1LD_1LE0LD_1RF1LG_---0RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LA1RD_1RE0RD_1LF1RG_---0LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
