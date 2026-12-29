(* SBC7_7367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7367_00 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF1RB_0RC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF1LB_0LC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7367_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RF_1RF1RG_0RC0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LF_1LF1LG_0LC0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7367_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RD_0LE1RG_1RF1LB_0RC0LD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LD_0RE1LG_1LF1RB_0LC0RD_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7367_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE0LC_0RF0LC_1RG1RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7367_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE0LC_1RA0LC_1RG1RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_7367_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_1RC1RG_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_1LC1LG_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_7367_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LB_1RC0LB_1RC1RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RB_1LC0RB_1LC1LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_7367_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LE_1RC0LB_1RC0RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RE_1LC0RB_1LC0LG_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101011 d1=101111 d1a=10111 *)
Lemma sbc7_7367_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LF_0RD0LB_1RC0RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RF_0LD0RB_1LC0LG_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [0;0;1;0;0;1] [1;0;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_7367_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1LE1LF_1RC0LB_1RC0RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0LF_1RE1RF_1LC0RB_1LC0LG_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7367_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RF_1RE1RF_0RC0LD_0RG0LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7367_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1RE0LA_1RF0RE_0RA0RC_1LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7367_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1RE0RG_0RC0RF_1RA1RE_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7367_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1RE1RA_0RC0RF_1RA1RE_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7367_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0RG_1RE1RG_0RC0RF_1RA1RE_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
