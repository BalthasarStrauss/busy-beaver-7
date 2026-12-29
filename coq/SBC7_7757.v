(* SBC7_7757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LB_1RB1LD_0RF0RB_1RG0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LB_1RB1LD_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LC_1RG0LB_1RF---_1RA0RE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LC_1RG0LB_1RF---_1RA0RE_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LC_1RG0LB_1RF---_1RA0RE_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LF_1RB1LD_1RA0RB_---1RG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LF_1RB1LD_1RA0RB_0RG1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LG_1RB1LD_0RF0RB_0LC0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=- *)
Lemma sbc7_7757_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LG_1RG0LB_1RF---_1RA0RE_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_0RG0LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_0RG0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_0RG0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7757_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0RF_1RB1LD_0RF0RB_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
