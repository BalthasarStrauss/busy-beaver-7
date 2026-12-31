(* SBC7_11289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_1LD0LB_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_1LD0RC_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11289_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_1LD0RC_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_03 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_1LD0RF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11289_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_1LD1LD_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11289_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1RF0LC_0LF1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1001 d1a=1001 *)
Lemma sbc7_11289_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1RF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] [1;0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LB_1LG0LF_1LD---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11289_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_0RF0LC_1RC0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11289_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_0RF0LC_1RC0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11289_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_0RF0LC_1RC1LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_1LF0LC_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_1LF0LC_1RC1RD_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_1RC0LF_1LD---_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11289_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0RG_0LF0LC_1RC0RC_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
