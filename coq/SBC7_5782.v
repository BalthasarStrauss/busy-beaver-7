(* SBC7_5782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5782_00 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF0RD_0LE---_0RB0RG_0LG0LC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5782_01 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF0RD_0LE---_0RB1RG_0LG0LC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5782_02 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1LE---_0RA0LB_1RA0LB_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5782_03 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1LE---_0RA0LB_1RA0LB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5782_04 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1LE---_0RA0LB_1RE0LB_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5782_05 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1LE---_0RA0LB_1RE0LB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5782_06 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1LE---_0RA0LB_1RF0LB_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5782_07 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1LE---_0RA0LB_1RF0LB_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5782_08 : ~halts (TM_from_str "1RB0RE_0LC1RG_1LF1RD_1RE0LE_0RC1LF_0LD0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5782_09 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RA1LD_0LE0RB_1RF1LB_1LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5782_10 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LB_0RA0RF_1LC0LB_1RC0RD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5782_11 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LB_0RA1LA_0LF0RD_1RC---_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5782_12 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LB_0RA1RF_1LC0RD_1RC1LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5782_13 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LC_1RE0LA_1LB1RF_0RE0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5782_14 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RF0LD_1RE0LE_0RB0LC_1LC---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
