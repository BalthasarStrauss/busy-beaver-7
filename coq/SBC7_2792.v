(* SBC7_2792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2792_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0LD_1LA1LD_1RA1RF_1RG0RG_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2792_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0RA_1RE1LG_0RF0RB_1LF1RA_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2792_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0RD_0LE1LD_1RA1RF_0LB0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2792_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0RD_0LE1LD_1RA1RF_1RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_07 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2792_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RB0LC_0RF---_1RG0RD_1RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
