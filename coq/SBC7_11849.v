(* SBC7_11849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11849_00 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD1RE_1RA1LD_1RF0RC_0RG0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11849_01 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD1RE_1RA1LD_1RF0RC_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11849_02 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD1RE_1RA1LD_1RF0RC_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11849_03 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD---_0LE1LG_0RG0LB_0LB1LF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11849_04 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD---_0LE1LG_0RG0LF_0LB1LF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11849_05 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD---_1LE0RE_1RG0LB_0LD0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11849_06 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_0LA0RB_1LE0LB_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11849_07 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RC_1LE0RB_1LE0LB_0RF0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=0111 *)
Lemma sbc7_11849_08 : ~halts (TM_from_str "1RB1RE_1RC1LF_1RD0RG_0LA0RB_1LE0LB_0RF0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11849_09 : ~halts (TM_from_str "1RB1RE_1RC1LG_0LD1RE_1RA1LC_0RG0RF_1LG---_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11849_10 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD---_0LE1RE_0RA0RF_0LG0RD_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11849_11 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD---_1LF1LE_1RF0LD_1LG0RF_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11849_12 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0RG_1LE0LD_1RF0LD_1LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11849_13 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD1RG_---0LE_1RA0LF_1LA1LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11849_14 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0RC_1LB0RD_1RF0LG_0LE---_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.
