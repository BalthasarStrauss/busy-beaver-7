(* SBC7_12228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12228_00 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE1LD_1LB0RF_1RF0LC_---0RA_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_01 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RD0RC_1LE0RG_1LA0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_1LD0LC_1RE0LG_1RA0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12228_02 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RE0LD_1LE---_1LC1RF_1RA1LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12228_03 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RF1LD_0LE1LB_1RC---_1LB1RA_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_12228_04 : ~halts (TM_from_str "1RB1RG_0LC1LA_---1LD_0LE0LE_1LF1LB_1RE1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_---1RD_0RE0RE_1RF1RB_1LE1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_12228_05 : ~halts (TM_from_str "1RB1RG_0LC1LA_---1LD_1LE0LE_1LF1LB_1RE1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_---1RD_1RE0RE_1RF1RB_1LE1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_12228_06 : ~halts (TM_from_str "1RB1RG_0LC1LA_---1LD_1RC0LE_1LF1LB_1RE1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_---1RD_1LC0RE_1RF1RB_1LE1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12228_07 : ~halts (TM_from_str "1RB1RG_0LC1LA_0RF0LD_0LE---_1RC1LB_1LD0RA_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_0LF0RD_0RE---_1LC1RB_1RD0LA_0LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12228_08 : ~halts (TM_from_str "1RB1RG_0LC1LA_1LF1RD_0RE---_1RC1LF_1RA1LB_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_09 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_10 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_11 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_12 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE1LD_0LB0RB_0RF---_0RA0RE_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_13 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE1LD_0LB0RB_0RF---_0RA0RE_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12228_14 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE1LD_0LB1LF_0RF---_0RA0RE_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
