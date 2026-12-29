(* SBC7_1900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_00 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_0RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_01 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_1RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_03 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_04 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_05 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF0LC_1RG0RC_1RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_06 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_0LF1LF_1RG0RC_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_1900_07 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_0LG0LE_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1900_08 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=0100 d1a=- *)
Lemma sbc7_1900_09 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_0LG1LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1900_10 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_0RG0LE_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1900_11 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1900_12 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1900_13 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LG_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1900_14 : ~halts (TM_from_str "1RB0LC_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
