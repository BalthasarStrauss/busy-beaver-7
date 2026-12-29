(* SBC7_1578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_01 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LB0RE_1RC1RE_1RG1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1LC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RG0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RG0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1578_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RF1RD_1LD0RE_1RC1RE_1RG1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1578_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RG0RD_1RE1LE_1RC0RF_0RC---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1578_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RG1RD_0LF0RE_1RC---_1RA0RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_1578_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LC1RD_---0RE_1RF1RG_1RB0LD_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
