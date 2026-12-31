(* SBC7_11310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11310_00 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11310_01 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RE_1LC---_0RG0LF_0LA1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11310_02 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RF_0LE---_0LA1LE_0RG0LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11310_03 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RF_0LE---_0LA1LE_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11310_04 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RF_0LE---_0LA1LE_0RG0RD_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_11310_05 : ~halts (TM_from_str "1RB1RD_0RC1RA_0LD0RG_0RE0LE_1LF1LC_0LA---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_11310_06 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD0RB_0LE1RG_1RE0LF_1LC1LC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_11310_07 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD0RD_0LE0RB_1RC0LF_1LG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11310_08 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD---_0LE0RF_1LF0LE_1RG1LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11310_09 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11310_10 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11310_11 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_0LD0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11310_12 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_11310_13 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD0RG_1LA0LE_1LC1LF_1RE0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11310_14 : ~halts (TM_from_str "1RB1RD_0RC1RA_1RD1RF_1LE---_0LA0RF_0RG0LD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
