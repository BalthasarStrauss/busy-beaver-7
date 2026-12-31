(* SBC7_12573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12573_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_12573_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_0LB1LD_1RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_12573_02 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_0RE1LD_1RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_12573_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_0RF1LD_1RA0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12573_04 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_0RF1LD_1RA1RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_12573_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1LE_1RF0LC_1RF1LD_1RA0RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_12573_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1RC_1RE0RD_1LF0RA_---0LG_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12573_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1RF_---0LE_0LA1LE_0RG0LC_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12573_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB1RF_---0LE_0LA1LE_1LC0RG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12573_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_0LF0RE_0RA0LC_1RE1LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12573_10 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_0LF0RE_0RA0LC_1RE1LD_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12573_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_0LF0RE_0RA0LC_1RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12573_12 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_0LF0RE_0RA0LC_1RE1RC_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12573_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_1LF0RE_0RA0LC_1RG0RE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12573_14 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RA_0RC1LE_0RE0LF_1LB1LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
