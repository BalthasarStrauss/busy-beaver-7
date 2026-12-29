(* SBC7_4227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4227_00 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD---_1LE1RF_0LB1RA_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_01 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD---_1LE1RF_0LB1RA_0RG1RE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_02 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD---_1LE1RF_0LB1RA_0RG1RG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4227_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LA_0RE0LC_1LF0RG_1LG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0RA_0LE0RC_1RF0LG_1RG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4227_04 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LA_0RE0RE_1LF0RG_1LG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0RA_0LE0LE_1RF0LG_1RG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4227_05 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LA_1LC0RE_1LF0RG_1LG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0RA_1RC0LE_1RF0LG_1RG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_06 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LB_1LE1RF_0LB1RC_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_07 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LC_1LE1RF_0LB1RC_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_08 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LD_1LE1RF_0LB0RC_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_09 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LG_1LE1RB_0LB1RA_0RC0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_10 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0LG_1LE1RB_0LB1RA_0RC1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4227_11 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RD_1LD1RB_1LA0LB_---1LG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---1RG_1LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4227_12 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RD_1LD1RB_1LA0LB_---1LG_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---1RG_1LE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4227_13 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD0RD_1LD1RB_1LA0LB_---1LG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0LD0LD_1RD1LB_1RA0RB_---1RG_1LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4227_14 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1LF_1LE1RB_0LB1RA_---0RG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
