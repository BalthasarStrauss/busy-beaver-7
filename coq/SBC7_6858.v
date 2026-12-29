(* SBC7_6858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6858_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_0RE0RA_1RF1LG_0LE---_1LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6858_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_0RE0RA_1RF1LG_0LE---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6858_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_1LB0RF_0LA1LB_1LB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6858_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_1LB0RF_0LA1LB_1LB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6858_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RC_1LB0RF_0LA1LB_1LB0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6858_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_0LB---_1LB1RE_1RA1RE_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6858_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LB_0LC---_0LF1LE_1RF1RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6858_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LF_1LB0LF_1RG0LC_0RE0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6858_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LF_1LB0RF_1LB0LE_1RA1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6858_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_0LB---_0LF1LE_1RB1RA_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6858_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RE_1LE0RE_0RA1LF_0LD1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6858_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD0RD_1RA1RE_1LB---_1LB1LG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6858_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD0RE_---1LE_1RA1RF_1LB1RF_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1000 d1a=- *)
Lemma sbc7_6858_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD1RA_1LB1LE_0LG0LD_---0RA_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6858_14 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD1RA_1LE0RC_1RC1LF_1RD0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
