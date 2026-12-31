(* SBC7_12192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_00 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_01 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_05 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_06 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_07 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_08 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_09 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_10 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12192_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_1RB0RG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_12192_12 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RC_1RE0RD_0LA0RA_1LG0LC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12192_13 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RF_---0LE_0LA1LE_1RB0RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12192_14 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD---_0LF0RE_0RG0LC_1RG1LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
