(* SBC7_12284.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12284) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0LE1RA_1RD0LF_1LE1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_0LE0LF_1LC1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_0RE1RA_0LE1LB_1LC1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LC---_1LC1LF_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_0LE0LC_1LC1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LF_1RE1RA_1LC---_1LC1LF_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12284_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LG_0LE---_0LF1LE_1RF1RB_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12284_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LG_0LE---_0LF1LE_1RF1RB_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0RD_0LE1RA_1RD0LF_1LE1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12284_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LC_0LC0LE_1RA0LF_1RE1RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12284_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LE_0LC1RA_0RF1LE_1LC0LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12284_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LE_0LE1RA_0RF1LE_1LC0LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RA_1RE---_1LF1LE_1RC0LE_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12284_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RC_1RE0LF_0LD1RB_0LC1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12284_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1RD_0LE1RA_1RD0LF_1LE1LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
