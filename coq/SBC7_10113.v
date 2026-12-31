(* SBC7_10113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10113_00 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC1RD_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10113_01 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC1RD_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10113_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC1RD_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_10113_03 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0LC_0LE0RA_0LG1LA_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0RC_0RE0LA_0RG1RA_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_10113_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0LC_0LE0RA_0RG1LA_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0RC_0RE0LA_0LG1RA_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_10113_05 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0LC_0LE0RA_1RB1LA_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0RC_0RE0LA_1LB1RA_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_10113_06 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RB_1LE0RA_0LB0LF_0RG0LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_10113_07 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0RB_1LE0RA_1RB0LF_0RG0LA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_10113_08 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD1RD_0RE0LA_1LF0RG_0LA1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_10113_09 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD1RD_0RE0LD_1LF0RG_0LA0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10113_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LD_1LE1RB_0LA1RG_1LF0RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10113_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE0RG_0LA---_0LC1LE_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE0LG_0RA---_0RC1RE_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10113_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1LB_0LA---_0LC1LE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE1RB_0RA---_0RC1RE_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10113_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1LB_0LA---_0LC1LG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE1RB_0RA---_0RC1RG_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10113_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1RC_0LA---_0LC1LE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD0RG_1RE1LC_0RA---_0RC1RE_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
