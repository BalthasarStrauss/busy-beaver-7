(* SBC7_6931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6931_00 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LE_0LC0LF_1RG1LD_0RD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6931_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LE_0LC0LF_1RG1LD_1RD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6931_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LE_1LE0RE_0RA0LF_0LD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6931_03 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LE_1LE0RE_0RA0LF_0LD0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_6931_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LB0LF_1RG0LD_---1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6931_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6931_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6931_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6931_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RA_0LE0LF_1RB0LD_1RB1LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6931_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RA_1RE1RC_1LF0LE_1RG1LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6931_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RB_0LE---_0RA0LF_1LB1LF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6931_11 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RB_0LE---_0RA0LF_1LB1LF_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6931_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RB_0RE1RA_1LF0LA_1RF0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6931_13 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0RB_1LC1RA_1LE0LF_0LB0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6931_14 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1LB_1LE0RE_0RA0LF_0LD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.
