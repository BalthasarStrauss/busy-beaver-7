(* SBC7_12036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12036_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_1LC0LD_1RA0RA_---0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12036_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RF0LD_1RA0LE_1LC1LG_0RB1RD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12036_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_0RG0RA_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_0RG0RA_0LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_0RG0RA_0LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_0RG0RA_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12036_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_1LA1RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12036_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_1RG0LA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12036_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LB_1RA1LE_1RG1RG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LG_1RA1LE_1RE0RA_1LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12036_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LA0LD_1LA1LD_1RA1RA_0RB0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1LE0LG_1RA1LE_0RC0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1LE0LG_1RA1LE_0RC0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1LE0LG_1RA1LE_0RC0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12036_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LB0LD_1RA1LD_0RB0RG_0RC0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
