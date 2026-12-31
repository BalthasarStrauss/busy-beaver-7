(* SBC7_9542.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9542) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9542_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
