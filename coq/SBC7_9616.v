(* SBC7_9616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LA---_1RG0LF_0RG1RB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LA---_1RG0LF_0RG1RB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LA---_1RG1LB_0RG0LA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LA---_1RG1LB_0RG0LA_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LC---_1RG0LF_0RG1RB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_0LC---_1RG0LF_0RG1RB_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LE---_1RG0LF_0RG1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LE---_1RG0LF_0RG1RB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LE---_1RG0LF_0RG1RB_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_09 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LE---_1RG1LB_0RG0LA_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9616_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LE---_1RG1LB_0RG0LA_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_9616_11 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LB_1RE0LG_1LC0RA_0RA---_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9616_12 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LE_0LC---_1RF1LC_1LG1RB_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_9616_13 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LE_1LC---_1RF1LC_1LG1RB_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9616_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0LF_1LA1RG_1RC1LA_---0LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.
