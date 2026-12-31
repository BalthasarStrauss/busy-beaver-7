(* SBC7_11723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11723_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RE_0LB0LF_1LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LE_0RB0RF_1RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11723_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RE_0LB0LF_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LE_0RB0RF_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11723_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RF_0LB0LF_1LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LF_0RB0RF_1RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11723_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD---_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD---_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11723_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD---_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD---_0RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11723_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11723_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD---_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD---_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11723_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD0LC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD0RC_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11723_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11723_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD0RD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11723_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1RC1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1LC1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11723_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1RC---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1LC---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11723_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1RC---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1LC---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11723_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1RC1LF_0LB0LD_1LE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1LC1RF_0RB0RD_1RE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11723_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RA---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LA---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
