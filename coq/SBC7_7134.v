(* SBC7_7134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_05 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA1LA_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA1RD_1RE0RC_1RF0LG_0LE---_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA1RD_1RE0RC_1RF0LG_0LE---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LB1LA_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LC1LA_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7134_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LC1RA_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LA_0RF0RE_0RD1RD_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LA_0RF0RE_0RD1RD_0RG0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1RA_0RF0RE_0RD1RD_0RG0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7134_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1RA_0RF0RE_0RD1RD_0RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
