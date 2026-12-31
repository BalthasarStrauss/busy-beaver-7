(* SBC7_11058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11058_00 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LF1LD_1LA0LD_1RA1RF_1RD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11058_01 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LG1LD_0LB0LD_0RF0RF_1RA---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_11058_02 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0RD_1LB0LD_0RF1LF_0LG---_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11058_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA1LD_1LA0LD_1RF0LB_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11058_04 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA1LD_1LA0LD_1RF0LD_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11058_05 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA1LD_1LA0LD_1RF1RF_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=- *)
Lemma sbc7_11058_06 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA1RD_1LE0RA_1LG0LF_---1LE_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=- *)
Lemma sbc7_11058_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA1RD_1LE0RA_1RG0LF_---1LE_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11058_08 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RB1LD_1LA0LD_1RF0LB_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11058_09 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RB1LD_1LA0LD_1RF0LD_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11058_10 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RB1LD_1LA0LD_1RF1RA_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11058_11 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RC1LD_1LA0LC_1RD0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11058_12 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RD0LD_1LC0LE_0RF1RG_1LD0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_11058_13 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_0LB1RE_1RF0LC_0RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11058_14 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_0LF0LC_1RA1RF_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
