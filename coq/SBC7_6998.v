(* SBC7_6998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RD_0RE0RB_0LF---_1LG1RD_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_01 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RD_0RE0RB_0LF---_1LG1RD_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_02 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RD_0RE0RB_0LF---_1LG1RF_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RD_0RE0RB_0LF---_1LG1RF_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RF_0RE0RB_1LD0LF_1LG---_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_05 : ~halts (TM_from_str "1RB1LA_0RC1RD_0RD0RF_0RE0RB_1LD0LF_1LG---_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_06 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA---_1RE0RB_1RF0LG_1LE0LD_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_07 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LB_0RE0RB_0LF0RG_1LG1RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_0LE0RB_1LC0RF_1RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_0LE0RB_1LC0RF_1RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_0LE0RB_1LC0RF_1RE0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_11 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_0LE0RB_1LC0RF_1RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_0LE0RB_1LC0RF_1RE1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6998_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_0RE0RB_1LF---_0RC0LG_1RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6998_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_1RE0RB_1LC0RF_1RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
