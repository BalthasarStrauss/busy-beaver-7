(* SBC7_1219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1219_00 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RE1LD_0LB1RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1219_01 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RE1LD_0LB1RA_0RF---_0RG0RE_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1219_02 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RE1RD_0LB0LF_0RF---_0RG0RE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1219_03 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RE1RD_0LB1RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1219_04 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RE1RD_0LB1RA_0RF---_0RG0RE_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1219_05 : ~halts (TM_from_str "1RB0LB_0LC1LE_---0LD_1LA1LD_0RF1LE_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_---0RD_1RA1RD_0LF1RE_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1219_06 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RA0LD_1LE0RF_1LB0RD_1RG1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LA0RD_1RE0LF_1RB0LD_1LG1LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1219_07 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RD0LD_1LA0RF_1LG1LC_0RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LD0RD_1RA0LF_1RG1RC_0LE0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1219_08 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RD0LD_1LA0RF_1LG1LC_0RE0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LD0RD_1RA0LF_1RG1RC_0LE0LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1219_09 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RD0LD_1LA0RF_1LG1LC_0RE1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LD0RD_1RA0LF_1RG1RC_0LE1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1219_10 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RE1LD_0LE1LB_0RF1RG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LE1RD_0RE1RB_0LF1LG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1219_11 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA---_1RG1LF_0LG0RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA---_1LG1RF_0RG0LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1219_12 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RC_---1LC_1LC0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LC_---1RC_1RC0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1219_13 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RC_---1LC_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LC_---1RC_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1219_14 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF0LD_1LA0RC_---1LC_1LG0RF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF0RD_1RA0LC_---1RC_1RG0LF_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
