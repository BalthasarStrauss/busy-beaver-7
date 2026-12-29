(* SBC7_230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_230_00 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_230_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_230_02 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_230_03 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE1LF_1LB1RC_0RA1RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_230_04 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE1LF_1LB1RC_0RA1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_230_05 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE1RF_1RA1RC_0RG0LF_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_230_06 : ~halts (TM_from_str "1RB---_0LC0LF_1RD1LB_0RE1RF_1RA1RC_0RG1LB_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_230_07 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0LD_0RB1LD_1RF0RE_1LC0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_230_08 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_1LB1LA_0RD1RG_0RG0RC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_1RB1RA_0LD1LG_0LG0LC_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_230_09 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_1LB1LA_0RD1RG_0RG0RC_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_1RB1RA_0LD1LG_0LG0LC_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_230_10 : ~halts (TM_from_str "1RB---_0LC0LG_0LA0RD_1RE0RB_0RF1RE_1LF1LB_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RA0LD_1LE0LB_0LF1LE_1RF1RB_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_230_11 : ~halts (TM_from_str "1RB---_0LC0LG_0LD1LB_1LE0LA_0RF1LB_1LC0RG_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RD1RB_1RE0RA_0LF1RB_1RC0LG_1LE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_230_12 : ~halts (TM_from_str "1RB---_0LC0LG_0LD1LB_1LE0LA_0RF1RB_1LC0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RD1RB_1RE0RA_0LF1LB_1RC0LG_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_230_13 : ~halts (TM_from_str "1RB---_0LC0LG_0RE0LD_1LB1LE_1RF1RA_1LC0RE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LE0RD_1RB1RE_1LF1LA_1RC0LE_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_230_14 : ~halts (TM_from_str "1RB---_0LC0LG_0RE1LD_0LB1LA_0RF1LD_1LB1RE_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LE1RD_0RB1RA_0LF1RD_1RB1LE_0RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
