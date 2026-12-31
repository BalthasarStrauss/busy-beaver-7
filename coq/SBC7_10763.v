(* SBC7_10763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10763_00 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RF_1LE0RA_1LG1LF_---0RB_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10763_01 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RF_1LE0RA_1RC1LC_0RB0LG_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10763_02 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RG_1LE0RA_1RC0LF_---1LG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10763_03 : ~halts (TM_from_str "1RB1RC_0LA0LE_0LD---_1RE0RD_1LF0RA_0LG0LF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_0RD---_1LE0LD_1RF0LA_0RG0RF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_04 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RA_0LF0RG_0RB1LE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_05 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RA_0LF0RG_0RB1RD_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_06 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RA_0LF0RG_1RB1LE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_07 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RA_0LF0RG_1RB1RD_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10763_08 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RA_0LF0RG_1RC1LE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_09 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RA_0LF0RG_1RC1RD_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_10 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RF_0LF0RG_1RB1LE_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10763_11 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RF_0LF0RG_1RB1RD_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10763_12 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0LB_1LE0RE_0LF1LG_1RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_0LD0RB_1RE0LE_0RF1RG_1LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10763_13 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0LB_1LE0RE_0LF1LG_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10763_14 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0RG_1LE1RA_1LF1LE_1RD1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
