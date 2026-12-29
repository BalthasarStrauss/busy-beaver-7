(* SBC7_6531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6531_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE0LD_1LC1LD_1LC1RF_1RC1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6531_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE0RD_1LB1RA_0LE1LF_1RA0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LE0LD_1RB1LA_0RE1RF_1LA0RB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6531_02 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE0RD_1LB1RA_1LE1LF_1RA0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LE0LD_1RB1LA_1RE1RF_1LA0RB_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6531_03 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE1RD_1LE---_1LA0LE_1RA1RC_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6531_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF0RD_0LE---_1LB1RC_0RE0LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6531_05 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF1RD_1LE0LD_1RA1LC_1RG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6531_06 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF1RD_1LE0LD_1RB0LD_1RA0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6531_07 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF1RD_1LE0LD_1RB0LD_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6531_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF1RD_1LE0LD_1RB0LD_1RA1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_6531_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF1RD_1LE0RD_0LB0LF_1RA0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6531_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RG0LD_0RE1LF_1LF1RC_0LB0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6531_11 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RG0LD_1RE0LG_1LF1RC_---1LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6531_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RG1LD_1RE1RD_0LF0LF_0RG1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6531_13 : ~halts (TM_from_str "1RB0RG_0LC0RG_0RG0LD_0LE---_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_0LG0RD_0RE---_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6531_14 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LA0RD_1RE0RF_1RF0LG_0RB---_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
