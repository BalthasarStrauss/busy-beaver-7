(* SBC7_11822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11822_00 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD1RE_0LA1LD_0RF0RB_1RG0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11822_01 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD1RE_0LA1LD_0RF0RB_1RG0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11822_02 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD1RE_0LA1LD_0RF0RB_1RG0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11822_03 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD1RE_0LA1LD_1RF0RB_0RG0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11822_04 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD1RE_0LA1LD_1RF0RB_1RG0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=011001 d1a=- *)
Lemma sbc7_11822_05 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD0RE_1RE1RA_1LA0LF_---1LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_06 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD0LG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11822_07 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_08 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_09 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_10 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD1LG_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11822_11 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD1LG_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_12 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF0RG_1RD0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_13 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF0RG_1RD0LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11822_14 : ~halts (TM_from_str "1RB1RE_1RC0RC_0RD1LF_0LE0RA_1LF1LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
