(* SBC7_2505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_2505_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1RD_1LA0LB_1RF1RG_1RB1RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_2505_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1RD_1LA0LB_1RF1RG_1RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1RD_1LA0LG_1RF1RC_0RB0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_0RG1RD_1LA0LG_1RF1RG_0RB0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_0RB0LG_1RF---_1RD0RD_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_0RB1RF_1RC---_0RG---_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_0RB1RF_1RC---_1LD0RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_0RB1RF_1RC---_1LD0RG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LA1RF_1RC---_0RG---_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LA1RF_1RC---_1LD0RG_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2505_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LC---_0RA0RF_1RE0LG_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2505_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LC---_0RA0RF_1RE0RG_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2505_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LC0RE_0RA0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2505_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0LD_1LC1LC_1RC0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2505_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LG_1RF0LC_1RC1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
