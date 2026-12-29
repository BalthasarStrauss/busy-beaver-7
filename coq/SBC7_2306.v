(* SBC7_2306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2306_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LC_1RA0LA_1RG0RF_0RB0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2306_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LC_1RA1RD_0RG0RF_1RD0RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LD_1RE1LG_0RB0RF_---1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RD_1LE1RG_0LB0LF_---1LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0LD_1LA1LF_1RB1LG_1LC0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RE0RD_1RA1RF_1LB1RG_1RC0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0LD_1LE1LF_1RB1LG_1LC0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RE0RD_1RE1RF_1LB1RG_1RC0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2306_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0RD_0RF0LB_1RF0RG_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2306_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LE0RD_0RF0LB_1RF1RB_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2306_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_0RE---_0RB1RE_1LE1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_0LE---_0LB1LE_1RE1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2306_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_0RE---_0RB1RE_1RD1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_0LE---_0LB1LE_1LD1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_09 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_0RE---_0RB1RE_1RE1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_0LE---_0LB1LE_1LE1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_1LE---_0RB1RE_1LG0RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_1RE---_0LB1LE_1RG0LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_1RE---_0RB0RC_1RE1LG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_1LE---_0LB0LC_1LE1RG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_1RE---_0RB1RE_1LG0RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_1LE---_0LB1LE_1RG0LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0RD_---0LE_0RB1LG_1RE1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0LD_---0RE_0LB1RG_1LE1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2306_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0RD_0LA0LE_0RB0LG_1RE1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0LD_0RA0RE_0LB0RG_1LE1RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
