(* SBC7_7149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1LE1RA_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1RA---_1RC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1RA0LA_1RC0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1RA0LC_1RC0RB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1RA1LC_1RC0RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1RA1RC_1RC0RB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB1LD_1RE0LB_1RG1LA_0RD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB1LD_1RE0LB_1RG1RA_0RD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7149_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE0LD_0RE0LG_1RA0RC_1LC0RB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7149_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE1LD_0LB0LF_0RA0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7149_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE1LD_0LB0LG_0RA0RE_0RD0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7149_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE1LD_0LB0LG_0RA0RE_0RD0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_0LE---_0RF0LG_1LA0RB_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1LE---_0RA1LG_1LA0RB_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7149_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1LE---_0RA1LG_1LA0RB_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
