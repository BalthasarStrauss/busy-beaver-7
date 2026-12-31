(* SBC7_11854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11854_00 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD1RE_0LE0RA_1LF0RG_1RD0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11854_01 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD1RG_0LE0RA_1LF0RC_1RD0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11854_02 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD1RG_0LE0RA_1LF0RC_1RD0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11854_03 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB0LE_0RG0LE_0RA1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_11854_04 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB0LE_1RG0LE_0RA1LF_1RA0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_11854_05 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB0LE_1RG0LE_0RA1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11854_06 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB0RA_---0LA_0LF0RC_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11854_07 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB0RA_---0RE_0LF0RC_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11854_08 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB1LE_1RG0LC_---0RF_1LD1LF_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11854_09 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LB1RC_1RE0RD_1LF0RA_---0LG_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11854_10 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD---_0LF1RE_0RG0RD_0LB1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11854_11 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD0RF_1RB0LE_1RG1LC_0RA0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11854_12 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD---_0LE0RF_1RG1LD_0RG0LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11854_13 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0LE_0LC0RA_1LC1RF_0RG---_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11854_14 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD0LG_0LE0RA_0LG0RF_0RD---_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
