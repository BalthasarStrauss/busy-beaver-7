(* SBC7_6483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_6483_00 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RE_0LF0LE_1RF0RC_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_6483_01 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RF_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6483_02 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RF_0LF0LE_1RF0RC_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6483_03 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0LG_1LE---_0LF0RA_1RF1RB_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=110111 d1a=11011 *)
Lemma sbc7_6483_04 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0RB_0LE1RA_0LA0LG_1LD---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6483_05 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD1RA_0RE---_0RF0LG_1LG0RA_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_6483_06 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LC_0LF0RE_0RF1RD_1RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6483_07 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LE_1LF0LC_0RA1LD_1RG0LA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6483_08 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LE_1LF0LC_0RA1LD_1RG0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6483_09 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RC_1RE0LC_0LF0RA_0LB0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6483_10 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0LD_0LE0LF_1RF1LC_0RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_6483_11 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0LE_0LE0LC_1RF0LF_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6483_12 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RB_1LB1RA_1LG0LA_0LE---_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6483_13 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RB_1LB1RA_1LG0LA_0LE---_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6483_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_0LD---_1LA1LE_0RA0LD_1RG0LB_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
