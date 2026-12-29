(* SBC7_6414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6414_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_1RE1LD_1RF1LB_1RB1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD---_1RG1LE_1RG0LF_0RG1RA_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6414_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LA1LB_1RD---_0RG1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6414_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LA1LB_1RD0RC_1RG1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6414_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA0RF_0RG0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA0RG_0RC0LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6414_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA1RD_0RG0LA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA1RG_0RC0LA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA1RG_0RC0LA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA1RG_0RC0LA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB1RD_1RA1RG_0RC0LA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_0LD1LE_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_1LA1LE_1RG0LF_0RG1RA_0LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_1LA1LE_1RG0LF_0RG1RA_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6414_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD---_1LA1LE_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
