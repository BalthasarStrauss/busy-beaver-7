(* SBC7_10322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_10322_00 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LC0LD_1LA1RB_0LF0RB_---0RA_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_10322_01 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LC0LD_1LA1RB_1LF0RB_---0RD_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_10322_02 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RB_0LE---_0LA0LF_0RG0LC_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1LB_0RE---_0RA0RF_0LG0RC_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10322_03 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RB_1RE0LF_0LC1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1LB_1LE0RF_0RC1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10322_04 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD1RB_1RE0LF_0RC1RC_---0LA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD1LB_1LE0RF_0LC1LC_---0RA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10322_05 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD0RB_1LE1RA_---0LF_0LA1LG_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10322_06 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD0RB_1LE1RA_---0LF_0LA1RF_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111010 d1=111110 d1a=11 *)
Lemma sbc7_10322_07 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD0RD_1LE1RB_0LC1LF_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD0LD_1RE1LB_0RC1RF_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_10322_08 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD0RF_1LE0LE_0LA1LD_---1RB_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD0LF_1RE0RE_0RA1RD_---1LB_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_10322_09 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1RB_1LE0LA_0LF0LF_1LB1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1LB_1RE0RA_0RF0RF_1RB1RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_10322_10 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1RB_1LE0LA_0LF0LF_1LB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1LB_1RE0RA_0RF0RF_1RB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_10322_11 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1RB_1LE0LA_0LF0LF_1LB1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1LB_1RE0RA_0RF0RF_1RB1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10322_12 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0RE_1RE0LA_0RF---_1LG1RB_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10322_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10322_14 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1RB_0RE0LF_1LF1LB_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1LB_0LE0RF_1RF1RB_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
