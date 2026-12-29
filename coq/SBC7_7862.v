(* SBC7_7862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7862_00 : ~halts (TM_from_str "1RB1LD_0LC0RB_1LA0LD_0LE---_1LF1LB_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1RA0RD_0RE---_1RF1RB_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7862_01 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7862_02 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_0LE0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_0RE0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7862_03 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7862_04 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RE1LD_0LE1LB_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LB_1LE1RD_0RE1RB_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7862_05 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RA0LD_1RE0LG_1LF0RD_1LA0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LC_0LA0RD_1LE0RG_1RF0LD_1RA0RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7862_06 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RD1LC_1LF0RE_1LA0RE_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LC_0LD1RC_1RF0LE_1RA0LE_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7862_07 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RD1LC_1LF0RE_1LA0RG_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LC_0LD1RC_1RF0LE_1RA0LG_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7862_08 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RD1LC_1LF0RE_1LA1LC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LC_0LD1RC_1RF0LE_1RA1RC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7862_09 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RD1LC_1LF0RE_1LA1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LC_0LD1RC_1RF0LE_1RA1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7862_10 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RD1LC_1LF1RE_0RC1LB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LC_0LD1RC_1RF1LE_0LC1RB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7862_11 : ~halts (TM_from_str "1RB1LD_0LC0RC_0RF0RD_0LE0RG_1RC1LD_1LD1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7862_12 : ~halts (TM_from_str "1RB1LD_0LC0RC_1RF1RD_1LE0LA_---1LC_0LC1RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7862_13 : ~halts (TM_from_str "1RB1LD_0LC0RC_1RF1RD_1LE0LA_---1LC_1LE1RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_7862_14 : ~halts (TM_from_str "1RB1LD_0LC0RD_0LA1RD_0RE0LF_1LC1RA_0RG1LC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
