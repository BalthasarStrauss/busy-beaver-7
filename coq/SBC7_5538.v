(* SBC7_5538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5538_00 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LC_0LB0RE_1LD1LG_1RG---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5538_01 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD1LC_1LE1RA_0LC0LG_0RB0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5538_02 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE0LD_0RB1LG_1LE0LF_1RD0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5538_03 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_1LB0LF_0RD1LA_0RC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1LE1RD_1RB0RF_0LD1RA_0LC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5538_04 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_1LB1RE_0RD1LA_---0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1LE1RD_1RB1LE_0LD1RA_---0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5538_05 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RE1LD_1LB1RE_0RD1LA_0LC0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LF_1LE1RD_1RB1LE_0LD1RA_0RC0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5538_06 : ~halts (TM_from_str "1RB0RD_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5538_07 : ~halts (TM_from_str "1RB0RD_0LC1RG_0RE1LD_1LB0RE_1LF0RB_1RA0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_0LE1RD_1RB0LE_1RF0LB_1LA0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5538_08 : ~halts (TM_from_str "1RB0RD_0LC1RG_0RE1LD_1LB0RE_1LF0RE_1RA0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_0LE1RD_1RB0LE_1RF0LE_1LA0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5538_09 : ~halts (TM_from_str "1RB0RD_0LC1RG_0RF0LD_1LE1RD_1RF0LA_1RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5538_10 : ~halts (TM_from_str "1RB0RD_0LC1RG_0RF1RD_1LE0LC_1RF0LD_1RA0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5538_11 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LD1LC_1RE0LB_1LC0RF_0RD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1RD1RC_1LE0RB_1RC0LF_0LD1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5538_12 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LD1LC_1RE0LB_1LC0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1RD1RC_1LE0RB_1RC0LF_1LG1LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5538_13 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LG0RD_1RE0LC_1LF0RA_1LD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1RG0LD_1LE0RC_1RF0LA_1RD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5538_14 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE0LD_1LB1RF_0RB1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
