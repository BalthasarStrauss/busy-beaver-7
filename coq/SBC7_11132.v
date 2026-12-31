(* SBC7_11132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11132_00 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LG0LD_1LE1LC_1RF1RE_0RD1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11132_01 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LG0LD_1LE1LC_1RF1RE_0RD1RA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11132_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LG0LD_1LE1LC_1RF1RE_0RD1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_0LD0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_04 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_0LE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_0RG0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_06 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_1RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_07 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_1RG0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_08 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_1RG0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_11132_09 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1LE_0RC0RF_1RG0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1111 d1a=1 *)
Lemma sbc7_11132_10 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LA1LC_1RF1LE_0LE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11132_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RC1RF_1LF1RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11132_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LB_0LG---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11132_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LB_0LG---_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11132_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LB_1LG---_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
