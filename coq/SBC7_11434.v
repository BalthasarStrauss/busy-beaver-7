(* SBC7_11434.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11434) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11434_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RA0LC_1RA1LE_1RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11434_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RE1LC_0RA1LG_0LC0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11434_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RE1LC_0RA1LG_0LC0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11434_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RG1LC_0RA---_0LC0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11434_04 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RG1LC_0RA---_0LC0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11434_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RG1LC_0RA---_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11434_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0LE_1RG1LC_0RB1LE_0LB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_11434_07 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1LE1LE_0LA0LD_0RC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11434_08 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1LG0RE_0LF---_0RC0RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11434_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1LG0RE_0LF---_0RC1LF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11434_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1LG0RE_0LF---_0RC1RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11434_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RG1RE_1LB0LE_0RC0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11434_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RG1RE_1LB0LE_0RC0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11434_13 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RD_1LA1RE_1LF0RG_0RB0LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11434_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RE_1RG1LC_---1LA_0LC0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
