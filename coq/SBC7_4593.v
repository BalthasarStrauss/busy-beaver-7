(* SBC7_4593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4593_00 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LF0RD_1RE1LC_0RC0RA_1LD0LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4593_01 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LF0RD_1RE1LC_0RC0RA_1LD0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4593_02 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LF0RD_1RE1LC_0RC0RA_1LD0LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4593_03 : ~halts (TM_from_str "1RB0RA_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_4593_04 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LE1LD_0RE0LF_1RA1RA_0LC0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_4593_05 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LE1LD_0RE0LG_1RA1RF_1RB---_0LC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_4593_06 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LG1LD_0RE0LF_1RA1RA_0LC0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_4593_07 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LG1LD_0RE0LF_1RA1RA_0LC0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4593_08 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LB_0RE1LE_1LF0RB_0LG1RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4593_09 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RF1LD_1RC0LE_0LC0LG_0RA0RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4593_10 : ~halts (TM_from_str "1RB0RA_0LC1RF_---0RD_1RE1LF_0RF0RA_0LG0RD_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4593_11 : ~halts (TM_from_str "1RB0RA_0LC1RF_---1RD_1RE1LF_0RF0RA_0LG0RD_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4593_12 : ~halts (TM_from_str "1RB0RA_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_4593_13 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LA0LD_1LE1LC_1RC0RG_1RE1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4593_14 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LA0LD_1LE1LC_1RC0RG_1RE1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
