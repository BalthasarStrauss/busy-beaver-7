(* SBC7_6297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1RA0LB_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1RA0LB_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1RA0LD_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1RA1RA_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1RA1RA_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_6297_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA0LB_0RB---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_6297_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA0LB_0RB---_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA0LB_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA0LB_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA1RA_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA1RA_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LE0LB_1RA0LB_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6297_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LE0LB_1RA0LB_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6297_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LE0LB_1RA0LB_1RG---_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6297_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LE0LB_1RA0LB_1RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
