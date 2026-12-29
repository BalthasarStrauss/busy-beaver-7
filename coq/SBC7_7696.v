(* SBC7_7696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7696_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_0RF---_1RB0RF_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_0LF---_1LB0LF_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7696_01 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_1RF---_0LF0RA_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_1LF---_0RF0LA_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7696_02 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_1RF---_0LF0RA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_1LF---_0RF0LA_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7696_03 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0LA0LD_1RF---_1LB0RA_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0RA0RD_1LF---_1RB0LA_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_7696_04 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LE_0RE0LD_0RA1LF_0LA---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RE_0LE0RD_0LA1RF_0RA---_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_7696_05 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LF_0RD1LE_0LA---_0RA0LD_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0RF_0LD1RE_0RA---_0LA0RD_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_7696_06 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RA_0LE1RB_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_7696_07 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RA_0LE1RB_1RA0LF_1LD0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_7696_08 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RA_0LE1RF_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7696_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA0RD_0RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA0LD_0LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7696_10 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA1RB_0RB---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA1LB_0LB---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7696_11 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA1RB_0RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA1LB_0LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7696_12 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LA1RB_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RA1LB_1LB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7696_13 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LF0RD_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RF0LD_1LB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7696_14 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0RE_0LA1LF_0LF1RB_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD0LE_0RA1RF_0RF1LB_1LB0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.
