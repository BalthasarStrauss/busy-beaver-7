(* SBC7_11368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11368_00 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA1RB_1LF0LE_1LB0RC_0LG1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA1LB_1RF0RE_1RB0LC_0RG1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11368_01 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA1RB_1LF0LE_1LB0RC_1LG1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA1LB_1RF0RE_1RB0LC_1RG1RB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11368_02 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA1RB_1LF0LE_1LB0RC_1LG1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA1LB_1RF0RE_1RB0LC_1RG1RB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11368_03 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RE1LA_0RG0LC_0RF---_1LG1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11368_04 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LB_1LA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11368_05 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RF1LA_1LC0RE_0RF0LD_1LA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11368_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_---0LD_0RE1RG_0LF0RA_1RA1LG_0LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_11368_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LD1LC_0RA1LE_1LF0RA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0RD1RC_0LA1RE_1RF0LA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_11368_08 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LD1LC_0RA1RF_1LG0RA_0LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0RD1RC_0LA1LF_1RG0LA_0RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11368_09 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE1RD_0RG0LE_1RF1LC_0RA---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11368_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA1LB_1RC0RE_0LF0LF_0LA0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA1RB_1LC0LE_0RF0RF_0RA0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;1;0;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11368_11 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RE0RA_0RC0RG_1LF0LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LE0LA_0LC0LG_1RF0RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11368_12 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RE0RA_0RC0RG_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LE0LA_0LC0LG_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11368_13 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RE0RA_0RC1LC_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LE0LA_0LC1RC_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11368_14 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RE0RA_0RC1LD_1LF0LA_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LE0LA_0LC1RD_1RF0RA_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
