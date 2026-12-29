(* SBC7_5232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5232_00 : ~halts (TM_from_str "1RB0RC_1LA1RD_0RF0LD_1LE0RC_1RF0LE_1LA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5232_01 : ~halts (TM_from_str "1RB0RC_1LA1RD_1LE0RB_1RE0RC_0LF0RE_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_5232_02 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RA1RD_0LE0LC_1RG1LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_5232_03 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RA1RD_0LE0LC_1RG1LF_0LD0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_5232_04 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RA1RD_0LE0LC_1RG1LF_1RC0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_5232_05 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RA1RD_0LE0LC_1RG1LF_1RE0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5232_06 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB---_1RC1LF_1LA0LG_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5232_07 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0LE_1RC1LF_0LG0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5232_08 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0LE_1RC1LF_0LG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5232_09 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0LE_1RC1LF_1LG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5232_10 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0LE_1RC1LF_1LG0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_5232_11 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0LG_1RC1LF_---0LD_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5232_12 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0RF_1RC1LF_0LG0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_5232_13 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LE0LF_1RC1RF_1RC1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5232_14 : ~halts (TM_from_str "1RB0RC_1LA1RF_---0LD_1LE0RG_1LF1LA_1RD1RA_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.
