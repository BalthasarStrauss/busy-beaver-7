(* SBC7_5013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5013_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RE0LD_0LB1RG_1RA0RF_0RE---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5013_01 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LD1LD_1LE1LF_1LA1RE_---1LG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_0RD1RD_1RE1RF_1RA1LE_---1RG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5013_02 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LA1LE_0LD0LF_1LG0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RA1RE_0RD0RF_1RG0RD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5013_03 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LA1LE_0LD0LF_1LG0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RA1RE_0RD0RF_1RG0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5013_04 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LF1LE_0LD0LG_0LA0RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RF1RE_0RD0RG_0RA0LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5013_05 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1LF1LE_0LD0LG_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1RF1RE_0RD0RG_0RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5013_06 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RE0LD_0LB0RB_1RA0RF_0RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5013_07 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RE0LD_0LB1RE_0RC0RF_0RG---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5013_08 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RE0LD_0LB1RG_1RA0RF_0RE---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5013_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RE0LD_0LB1RG_1RA0RF_0RE---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5013_10 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RE0LD_0LB1RG_1RA0RF_0RE---_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_5013_11 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1LD_0LE1LG_1LF---_1LA0LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1RD_0RE1RG_1RF---_1RA0RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_5013_12 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1LD_0LE1LG_1LF---_1LA0RA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1RD_0RE1RG_1RF---_1RA0LA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_5013_13 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1LD_0LE1LG_1LF---_1LA0RC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1RD_0RE1RG_1RF---_1RA0LC_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_5013_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1LD_0LE1LG_1LF---_1LA0RD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1RD_0RE1RG_1RF---_1RA0LD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.
