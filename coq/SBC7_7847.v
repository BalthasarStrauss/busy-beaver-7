(* SBC7_7847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_04 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=1011 *)
Lemma sbc7_7847_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE---_1RA1LE_0RB0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7847_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0LE_1LE0LG_1RA1LE_0RB1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7847_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RA_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0LA_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7847_11 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RB_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0LB_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7847_12 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RC_1RE1RG_0LB0RF_1LE0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7847_13 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RD_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0LD_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7847_14 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
