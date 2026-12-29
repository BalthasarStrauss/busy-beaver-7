(* SBC7_7034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_00 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0RC_1RE1RB_1RF1LG_0LE---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_01 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0RC_1RE1RB_1RF1LG_0LG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_02 : ~halts (TM_from_str "1RB1LA_1LC0LE_1RD0RC_1RE1RB_1RF1LG_1LD---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_03 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LG0RD_---1RE_1LA0RF_0LA1RC_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0RG0LD_---1LE_1RA0LF_0RA1LC_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_04 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LG0RD_1RA1RE_1LA0RF_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0RG0LD_1LA1LE_1RA0LF_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_05 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LG0RD_1RE1RE_1LA0RF_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0RG0LD_1LE1LE_1RA0LF_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7034_06 : ~halts (TM_from_str "1RB1LA_1LC0LF_0RA0LD_1LE1LE_1LB0LG_---1RC_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_0LA0RD_1RE1RE_1RB0RG_---1LC_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_07 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_1LG1RE_1LA0RF_0LA1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_1RG1LE_1RA0LF_0RA1RB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_08 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD0RD_1LG1RE_1LA0RF_0LA1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD0LD_1RG1LE_1RA0LF_0RA1RB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_09 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_1RC1RE_1LA0RF_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_1LC1LE_1RA0LF_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7034_10 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LG0RD_1RD1RE_1LA0RF_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1RG0LD_1LD1LE_1RA0LF_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_7034_11 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RD0RC_1RE1RG_1LA---_0LA1LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LD0LC_1LE1LG_1RA---_0RA1RG_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7034_12 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RE1LD_0LB0LG_1LB0RA_0RE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LE1RD_0RB0RG_1RB0LA_0LE0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7034_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RE1LD_0LB0LG_1LB0RA_0RE0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LE1RD_0RB0RG_1RB0LA_0LE0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7034_14 : ~halts (TM_from_str "1RB1LA_1LC0LF_1RE1LD_0LB1LG_1LB0RA_0RE0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RF_1LE1RD_0RB1RG_1RB0LA_0LE0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.
