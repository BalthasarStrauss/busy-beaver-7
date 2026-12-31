(* SBC7_9992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LC1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LC1RG_0LA1LC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LC1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LC1RG_0LA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LC1RG_0RF0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LC1RG_1RF0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LF1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LF1RG_0LA1LC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LF1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LF1RG_0LA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1LF1RG_1RF0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1RC1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1RC1RG_0LA1LC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1RC1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9992_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---0RE_1RC1RG_0LA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
