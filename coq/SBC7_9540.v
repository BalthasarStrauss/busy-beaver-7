(* SBC7_9540.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9540) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG1LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG1RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_0RG1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9540_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
