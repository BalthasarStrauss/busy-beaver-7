(* SBC7_12492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12492_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0LE_1RF0LC_0LB0RF_0RA0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12492_01 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0LF_0LA0LE_1LC1LF_1LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0RF_0RA0RE_1RC1RF_1RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12492_02 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_0LF0LE_1RB1LF_0RA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12492_03 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LA0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12492_04 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LD0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12492_05 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_1RB1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12492_06 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_1RG1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12492_07 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RF0LE_1LF0LC_0LC0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12492_08 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_---0LE_1RB1LF_0LA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12492_09 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_---0LE_1RB1LF_0LA0LC_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12492_10 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_---0LE_1RB1LF_0LA0LC_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12492_11 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_---0LE_1RB1LF_0LA1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12492_12 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_---0LE_1RB1LF_0RF0LG_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12492_13 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_0RB0LE_1LF0RD_1LA---_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12492_14 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_1RB0LE_1RB1LF_0RA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
