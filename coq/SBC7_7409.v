(* SBC7_7409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7409_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7409_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7409_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7409_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LB---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7409_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7409_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LB_0RB1RE_0RG0RF_1RA---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
