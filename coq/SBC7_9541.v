(* SBC7_9541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9541_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
