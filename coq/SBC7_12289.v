(* SBC7_12289.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12289) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12289_00 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD1LE_1LB1RA_0LF---_0LA1RD_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12289_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LE_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12289_02 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0LE_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_03 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_04 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_05 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_06 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_07 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RC0RG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12289_08 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE---_1LF0LC_1RG0LE_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_09 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LB_1LF0LC_1RC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_10 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LB_1LF0LC_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12289_11 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LC_1LF0LC_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12289_12 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_13 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LE_1LF0LC_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12289_14 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LG_1LF0LC_1RC0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
