(* SBC7_6952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6952_00 : ~halts (TM_from_str "1RB1LA_0LC1RD_1RE0RD_0RB0LG_1RF---_1LA0RG_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6952_01 : ~halts (TM_from_str "1RB1LA_0LC1RD_1RE0RD_1RC0LF_1LA0RG_---0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_02 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1LA0LC_1RF0RF_1RG1RE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_03 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_0LG0RF_1RD1RE_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_04 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF0RF_1RD1LG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_05 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF0RF_1RD1LG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_06 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF0RF_1RG1RE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6952_07 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF1LE_1RD1RG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6952_08 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_09 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RG0RF_1RD1RE_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6952_10 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LC_1RG1RF_0LA0RG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_11 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LG_1RF0RF_1RD1LG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_12 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LG_1RF0RF_1RD1RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LG_1RF0RF_1RD1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6952_14 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0LG_1RF0RF_1RD1RE_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
