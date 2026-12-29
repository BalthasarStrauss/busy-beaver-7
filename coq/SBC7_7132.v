(* SBC7_7132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_1LD0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7132_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_1RE0RB_---0LF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7132_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RE0RB_---0RF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7132_05 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RE0RB_---0RF_1LC0RG_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1LF_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_0RG0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_0RG0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7132_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7132_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_1RE0RB_---0LF_1LC0RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7132_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LE1LA_1LF0RB_0LG1RB_0RD0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
