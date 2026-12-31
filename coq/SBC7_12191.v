(* SBC7_12191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12191_00 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_1RA1LE_0LF0LD_1RC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12191_01 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_1RA1LE_0LF0LD_1RC1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12191_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_1RA1LE_0LF0LD_1RC1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12191_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_1RA1LE_0LF0LD_1RC1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_12191_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RA0RB_---0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12191_05 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RA0RC_---0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12191_06 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RA0RC_---1RG_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12191_07 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RA0RE_---0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12191_08 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RA0RE_---1RG_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12191_09 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RA0RE_---1RG_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_12191_10 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RE_0LC1LD_0RF0RG_---1RE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12191_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12191_12 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12191_13 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12191_14 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB1RA_---0LE_0LA1LE_0LC0RG_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
