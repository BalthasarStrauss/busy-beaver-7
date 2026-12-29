(* SBC7_5028.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5028) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5028_00 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RG_1LE0RB_1LF0LE_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5028_01 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RG_1LE0RB_1RA0LF_1LE0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5028_02 : ~halts (TM_from_str "1RB0RB_1RC0LA_1RD0RG_1LE0RB_1RD0LF_1LE0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5028_03 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD---_1RE0LG_1LF0RE_0RA1LF_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_5028_04 : ~halts (TM_from_str "1RB0RB_1RC0LC_0LD0RA_---1RE_1LF1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5028_05 : ~halts (TM_from_str "1RB0RB_1RC0LC_0RD0LE_1LE1RF_0LB---_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_5028_06 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RA_---0LE_1LF1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_5028_07 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD0RA_---1RE_1LF1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5028_08 : ~halts (TM_from_str "1RB0RB_1RC0LD_0LD0LG_1LE0RC_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5028_09 : ~halts (TM_from_str "1RB0RB_1RC0LD_0LD0LG_1LE1LE_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5028_10 : ~halts (TM_from_str "1RB0RB_1RC0LD_0LD0LG_1RC1LE_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5028_11 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LA0LG_0RC1LE_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5028_12 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LA0LG_1LE1LE_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5028_13 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LA0LG_1LE1RC_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5028_14 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RE_1LB0LD_1RF1RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
