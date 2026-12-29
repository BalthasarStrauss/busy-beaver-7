(* SBC7_5318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5318_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_0LE0LB_0LF0RC_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_0RE0RB_0RF0LC_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5318_01 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA1LD_0LE0LB_0LF0RF_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA1RD_0RE0RB_0RF0LF_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5318_02 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RF0LD_1LE0RG_1LC0LB_---0RA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LF0RD_1RE0LG_1RC0RB_---0LA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5318_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LB0LD_0LE0LA_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5318_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LB0LD_0LE1LB_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5318_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LB0LD_0LE1RD_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5318_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LC0LD_1LA---_1LF0RE_1LG0RB_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_0RC0RD_1RA---_1RF0LE_1RG0LB_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5318_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0RA_1LE1LF_0RB0RG_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0LA_1RE1RF_0LB0LG_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5318_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0RA_1RE1LF_0RB0RG_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0LA_1LE1RF_0LB0LG_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5318_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE0RC_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5318_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE0RF_1RF1LC_0RG---_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_5318_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE0RF_1RF1LC_0RG---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5318_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE1LB_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5318_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE1LC_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5318_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE1RD_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
