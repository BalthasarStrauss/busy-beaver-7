(* SBC7_528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RB0RE_1LG0LC_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LB0LE_1RG0RC_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_528_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RB0RE_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LB0LE_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RD0RA_0LG0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LD0LA_0RG0RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RD0RA_0LG0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LD0LA_0RG0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RD0RA_1LG0LC_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LD0LA_1RG0RC_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_528_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RD0RA_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LD0LA_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_528_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RA0RD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LA0LD_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_0RF1LA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_0LF1RA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RE1LF_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LE1RF_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_528_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RE_0RA0RD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LE_0LA0LD_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RE_0RF1LA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LE_0LF1RA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_528_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0RF0RA_0LA0LB_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0LF0LA_0RA0RB_0RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
