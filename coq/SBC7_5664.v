(* SBC7_5664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5664_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_---1RA_0LE0RE_1LF0RC_1RC1LG_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5664_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LB_1RE0LF_1RF0RA_0LB1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RB_1LE0RF_1LF0LA_0RB1RE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF---_1LG0RD_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF---_1RG0LD_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF---_1LG1RD_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF---_1RG1LD_0LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5664_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF---_1RG---_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF---_1LG---_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF---_1RG---_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF---_1LG---_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF---_1RG0RD_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF---_1LG0LD_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_07 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF0RD_1LG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF0LD_1RG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF0RD_1RG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF0LD_1LG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_0RF1RD_1RG---_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_0LF1LD_1LG---_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_1RF0LB_1LE---_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_1LF0RB_1RE---_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_1RF0RB_1LE---_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_1LF0LB_1RE---_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5664_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1RE0LA_1RF0RB_1LE---_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1LE0RA_1LF0LB_1RE---_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5664_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LC_0RE1RG_0LF---_1RA0LB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5664_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LC_1RD1RE_0RF0RA_---0LB_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
