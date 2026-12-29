(* SBC7_7140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7140_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LD1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7140_01 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LE1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LF1RD_1LE0LC_0RC0RB_0LD1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LF1RD_1LE0LC_0RC0RB_0LD1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LB0LG_0RF0RB_0LC1RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LB0LG_0RF0RB_0LC1RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LC1LC_1RF0RB_0RG---_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_07 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LC1LC_1RF0RB_0RG---_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_08 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LC1LC_1RF0RB_0RG---_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LC1LC_1RF0RB_0RG---_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_10 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_0LC1LC_1RF0RB_0RG---_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_1LC0LG_1RF0RB_1RB1RD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA0LD_1LC1LG_1RF0RB_1RB1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7140_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA1LD_1RA0LG_0LD0RF_0RD1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7140_14 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RB0LD_1RE1LF_1RC0RB_---1LG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
