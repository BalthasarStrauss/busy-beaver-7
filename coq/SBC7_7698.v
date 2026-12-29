(* SBC7_7698.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7698) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7698_00 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7698_01 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RE_1RE0LE_0RF1LC_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7698_02 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7698_03 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RE_1RE1LC_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7698_04 : ~halts (TM_from_str "1RB1LC_1LA---_0LD0RE_1RE1RF_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7698_05 : ~halts (TM_from_str "1RB1LC_1LA---_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7698_06 : ~halts (TM_from_str "1RB1LC_1LA---_0LD1LF_1RD1RE_0RG0RF_0LC0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7698_07 : ~halts (TM_from_str "1RB1LC_1LA---_0LD1RG_1RE1LD_1RF0RC_1RA0RE_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7698_08 : ~halts (TM_from_str "1RB1LC_1LA---_0RD0LC_1LF1RE_0RF1RA_0LG0RC_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7698_09 : ~halts (TM_from_str "1RB1LC_1LA---_0RD1RB_1LG1RE_0RG0LF_1RC0LC_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7698_10 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LE_1RE1LD_1LG1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7698_11 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE1LD_0LG1RF_1RA0RE_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7698_12 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE1LD_1LD1RF_1RA0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7698_13 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE1LD_1LD1RF_1RA0RE_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7698_14 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE1LD_1LG1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
