(* SBC7_584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_584_00 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LA_1LE1RB_1LF0RG_1RE0LB_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RA_1RE1LB_1RF0LG_1LE0RB_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_584_01 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LB_1RE1LF_0RA0RF_0LE0RG_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RB_1LE1RF_0LA0LF_0RE0LG_0LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_584_02 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LB_1RE1LF_0RA0RF_0LE0RG_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RB_1LE1RF_0LA0LF_0RE0LG_0LD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_584_03 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1LB_1RE1LF_0RA0RF_1RB0RG_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD1RB_1LE1RF_0LA0LF_1LB0LG_0LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_584_04 : ~halts (TM_from_str "1RB---_1LC0LB_1LD1RB_1RE0LF_0RG0RF_0RA0RD_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_584_05 : ~halts (TM_from_str "1RB---_1LC0LB_1LE0LD_0RA0RE_1RF0LD_0RG0RD_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_584_06 : ~halts (TM_from_str "1RB---_1LC0LB_1LE1LD_0RE0LG_1RG0LF_0RD0LA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RE1RD_0LE0RG_1LG0RF_0LD0RA_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_584_07 : ~halts (TM_from_str "1RB---_1LC0LB_1RC0RD_1RF1LE_0LB0RC_1LB0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_584_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RC0RD_1RF1LE_0LB0RC_1LC0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_584_09 : ~halts (TM_from_str "1RB---_1LC0LB_1RC1RD_1RF0RE_1LD1LF_0RG1LB_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_584_10 : ~halts (TM_from_str "1RB---_1LC0LB_1RC1RD_1RF0RE_1LD1RA_0RG1LB_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_584_11 : ~halts (TM_from_str "1RB---_1LC0LB_1RC1RD_1RF0RE_1LD1RA_0RG1LB_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_584_12 : ~halts (TM_from_str "1RB---_1LC0LB_1RC1RD_1RF1RE_1LB1LF_0RG0RE_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_584_13 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RF1LE_1RF0RD_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_584_14 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RG0RE_1RF1RA_1RG0RD_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
