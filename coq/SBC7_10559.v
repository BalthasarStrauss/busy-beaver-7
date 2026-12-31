(* SBC7_10559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10559_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_1LE1LB_1RF---_0LA1RC_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10559_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF0LD_1LE1LB_1RF---_0LA1RC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10559_02 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LE0LD_1LC1LG_1LF0RF_1RE0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_0RE0RD_1RC1RG_1RF0LF_1LE0LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10559_03 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LE0LD_1LC1LG_1LF0RF_1RE1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_0RE0RD_1RC1RG_1RF0LF_1LE1LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10559_04 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LE0LD_1LC1LG_1LF0RF_1RE1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_0RE0RD_1RC1RG_1RF0LF_1LE1LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_10559_05 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0LB1LF_0RG0LB_---0LC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0RB1RF_0LG0RB_---0RC_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10559_06 : ~halts (TM_from_str "1RB1RA_1LC1LC_1LD0RD_1RE0LB_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10559_07 : ~halts (TM_from_str "1RB1RA_1LC1LC_1LD1RD_1RE0LB_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10559_08 : ~halts (TM_from_str "1RB1RA_1LC1LC_1LE0RD_0RF0LC_1RF0LA_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10559_09 : ~halts (TM_from_str "1RB1RA_1LC1LC_1LF0RD_0RE0LD_0LC0RG_1RE0LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10559_10 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RD0LB_0LF0RE_1RF1RC_0LA1LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10559_11 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LD0LB_0RA---_0LF0RA_1LB0LG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0RD0RB_0LA---_0RF0LA_1RB0RG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10559_12 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LE1LF_0LB0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RE1RF_0RB0LA_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10559_13 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LE1LF_0LB0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RE1RF_0RB0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10559_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LE1LF_0RD0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RE1RF_0LD0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
