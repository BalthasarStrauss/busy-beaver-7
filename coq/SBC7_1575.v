(* SBC7_1575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_00 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD0LG_0RE0RD_1LF0RC_0LC---_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1575_01 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD0RE_1RE0LE_0RG0LF_0LD---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1575_02 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE0LB_1RF1LE_0LD1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_1575_03 : ~halts (TM_from_str "1RB0LB_1LA1LC_0LC1LD_1RE1LD_1RA1RF_---1RG_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_1575_04 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1RE0LD_0RF0RG_1RC1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_1575_05 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1RE0LD_0RF0RG_1RC1RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_1575_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA0RD_1RE0LD_0RF1RG_1RC1RF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1575_07 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF0LB_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1575_08 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF1LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF1RA_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_10 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF1RF_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_12 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LA0RE_1RF1RG_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LF0RE_1RF1LC_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1575_14 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1RD_0LF0RE_1RF1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
