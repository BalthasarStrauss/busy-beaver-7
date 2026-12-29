(* SBC7_5927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5927_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_1LB1LE_0LF1LA_1LD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_1RB1RE_0RF1RA_1RD0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5927_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG0RD_1LB1LE_0LF1LG_1LD0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG0LD_1RB1RE_0RF1RG_1RD0RF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_5927_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_0RB0LB_0LF0RG_0LD---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_0LB0RB_0RF0LG_0RD---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5927_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_0RB0LF_0LF0RG_0LD---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_0LB0RF_0RF0LG_0RD---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_5927_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LG1LD_1RB---_0RF1RB_1RG1LB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RG1RD_1LB---_0LF1LB_1LG1RB_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5927_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA0LD_1LC0LB_1RF1LB_0RC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5927_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA0LD_1LC0LD_1RF1LB_0RC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5927_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA0LD_1LC1LF_1RF1LB_0RC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5927_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA0LD_1LE0RG_1RB0LF_0LC1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LA0RD_1RE0LG_1LB0RF_0RC1RD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5927_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA1LD_1LC1RG_1RC1RF_---0LD_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5927_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RA1LD_1RB0LF_1RA0RG_0LD---_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5927_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB0LD_1LE1RG_1RB0LF_1LD0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB0RD_1RE1LG_1LB0RF_1RD0LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5927_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1RB0LF_1LF0RC_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1LB0RF_1RF0LC_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5927_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1RB0LF_1LF0RC_1LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1LB0RF_1RF0LC_1RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5927_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RB1LD_1RB0LF_1LF0RC_1LG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LB1RD_1LB0RF_1RF0LC_1RG0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
