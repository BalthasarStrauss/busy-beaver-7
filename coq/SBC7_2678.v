(* SBC7_2678.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2678) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2678_00 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2678_01 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_1RE0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2678_02 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA0LE_1LF0LF_1RD1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2678_03 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA1LE_1LA0LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2678_04 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA1LE_1LA0LF_1RG0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_2678_05 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LA1LE_1LA0LF_1RG1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_06 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RG_1LE0RA_1LA1LF_1LD0LB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_07 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_0LG0LB_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_08 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_0LG1RD_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_09 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_1LD0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_10 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_1LD0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_11 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_1LG0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_12 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_1LG1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_13 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE0RA_1LA1LF_1LG1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_2678_14 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RB_1LE1LF_1LA1LF_1LG1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
