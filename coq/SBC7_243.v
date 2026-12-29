(* SBC7_243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_00 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RG1LE_0RF1RB_0RG0LF_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0LD_0LE1LA_1RF1LB_0RG0RF_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RE0RD_0RE1RA_1LF1RB_0LG0LF_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_243_02 : ~halts (TM_from_str "1RB---_0LC0RF_1LE0RD_1LB0RG_1RF0LD_0LC1RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_243_03 : ~halts (TM_from_str "1RB---_0LC0RF_1LG0LD_1LE0RA_1RB1LB_1RC1LF_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RG0RD_1RE0LA_1LB1RB_1LC1RF_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_243_04 : ~halts (TM_from_str "1RB---_0LC0RF_1RB1RD_1LC1LE_1LA0LD_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_243_05 : ~halts (TM_from_str "1RB---_0LC0RF_1RD0RC_1LE0LB_1LA0LD_0RG1RG_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_243_06 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0LE---_0RB1RF_0RG0LA_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_07 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0RE0LG_1LB1RC_0RD0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_08 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0RE1RC_1RA1RF_0RG0LA_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_243_09 : ~halts (TM_from_str "1RB---_0LC0RF_1RE0LD_1LC1LD_0RA1RF_1RC1RG_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_10 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1LD_0LE1LG_0RF0LB_1LB0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LE1RD_0RE1RG_0LF0RB_1RB0LG_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_11 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1LD_0LE1LG_0RF0LB_1LB0RG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LE1RD_0RE1RG_0LF0RB_1RB0LG_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_12 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE0LD_1LC1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_13 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE0LF_1LB1RG_0RE0LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_243_14 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE0LF_1LB1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
