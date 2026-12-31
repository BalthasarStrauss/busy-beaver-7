(* SBC7_12529.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12529) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12529_00 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD---_1RF0LE_1LD1LF_0LB0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12529_01 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0LA_1RF0LE_1RB0LC_1RB0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_02 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LE0LE_1LB0LF_1LD---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_03 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LE0LE_1LB0LF_1LD---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_04 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LE1LE_1LB0LF_0RD---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_05 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LF0LE_---0LC_1LB0LC_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_06 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LF0LE_---0LC_1LB0LC_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_07 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LF0LE_---1RD_1LB0LC_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_08 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LF1RE_---0RD_1LB0LC_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12529_09 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0RG0LE_1LB0LF_1LD---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12529_10 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_1RB0LE_0RF1LE_0LA0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12529_11 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_1RB0LE_0RF1LE_0LD0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12529_12 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_1RB0LE_1RB1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12529_13 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_1RB0LE_1RG1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12529_14 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LE_1RE0LC_0LF0RA_1RC---_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
