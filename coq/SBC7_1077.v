(* SBC7_1077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1077_00 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_0RE1LD_1LB1LA_1LE1LC_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1077_01 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_0RE1LD_1LB1LG_0LA1LC_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1077_02 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE1LD_0LF1RG_0LA1LC_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1077_03 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RB_0LE1RA_1RB1LF_1RF0LG_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_1077_04 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RE_1LC0RA_0LD0LF_1LE0RF_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LE_1RC0LA_0RD0RF_1RE0LF_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_1077_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RE_1LC0RA_1LF0LE_0LD0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LE_1RC0LA_1RF0RE_0RD0RC_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1077_06 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LE_0LE0RF_1RF1LD_0RB0LC_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1077_07 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LG_1RE0LF_1LD0RA_1LD0LF_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_1077_08 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LG_1RE0LF_1LF0RA_1LD0LF_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_1077_09 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RA_1LE0RB_0LG0LF_1RB1LE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1077_10 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RF_1LE0RC_1LB0LD_0LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1077_11 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RF_1LE0RC_1LB0LD_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1077_12 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RF_1LE0RC_1LB0LF_1LE0RD_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_1077_13 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RG_1LE0RB_1RE0LF_1LB1LE_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_1077_14 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RG_1LE0RB_1RE0LF_1LC1LE_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
