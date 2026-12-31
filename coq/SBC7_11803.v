(* SBC7_11803.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11803) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_11803_00 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RE_1LA1LE_1RB0RF_1RG0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_11803_01 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RE_1LA1LE_1RB0RF_1RG0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11803_02 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD1RG_---0LE_1RA0LF_1LA1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11803_03 : ~halts (TM_from_str "1RB1RE_1RC0LA_1RD0LD_0RE1RF_1LF1RA_0LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11803_04 : ~halts (TM_from_str "1RB1RE_1RC0LA_1RD0RG_0RE0RC_1RF1LE_0LE0LB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11803_05 : ~halts (TM_from_str "1RB1RE_1RC0LA_1RD1RG_0RE0RC_1RF1LE_0LE0LB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11803_06 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD1RE_0LA1LD_0RB0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11803_07 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD1RE_0LA1LD_0RB0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11803_08 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0RA_0LE1LB_0RG0RF_---0RC_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11803_09 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0RA_0LE1LB_0RG0RF_---0RC_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11803_10 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0RA_1RA1LB_0RG0RF_---0RC_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11803_11 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0RA_1RA1LB_0RG0RF_---0RC_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11803_12 : ~halts (TM_from_str "1RB1RE_1RC0LB_1RD---_0LE0RF_0RA1LB_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11803_13 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0LA_1LB0RC_0RF---_0RG1RD_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11803_14 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LE1RD_1RG0LF_---0LD_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
