(* SBC7_11841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11841_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LE_1LC0RA_0RF1RD_0LD---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11841_01 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LE_1LC0RA_1LC1RF_1LC---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11841_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LF_0LE0RA_1RA1RF_1LC0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11841_03 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1LC1LC_0LF---_1LB0LF_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11841_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1RE---_1LF1LE_1RC0LE_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11841_05 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RE_0LE0LF_1LA1LF_0RB0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11841_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RE_0LE0LG_1LA1LF_---0LD_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11841_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RE_0LE0LG_1LA1LF_---0LD_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11841_08 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RE_0LE0LG_1LA1LF_---0LD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11841_09 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RE_0LE0LG_1LA1LF_---0LD_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11841_10 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RE_0LE0LG_1LA1LF_---0LD_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_11841_11 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1LC_0LC1RE_0RA1LF_---0LG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11841_12 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RA_1LA1LG_1LD1LF_---0LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11841_13 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RA_1LC0LF_0RD0RB_0LA1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11841_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
