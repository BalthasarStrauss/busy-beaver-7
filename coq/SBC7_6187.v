(* SBC7_6187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE---_0LF1LE_1RF1RB_1LG1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE---_0LF1LE_1RF1RB_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE---_0LF1LE_1RF1RB_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE---_0LF1LE_1RF1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6187_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE0RB_1LC1RF_0RD0LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6187_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE1RB_0LF1LE_1RC1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6187_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE1RB_0LF1LE_1RC1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6187_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE1RB_0LF1LE_1RG1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_0LE1RC_0LF1LE_1RF1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6187_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_1LE0RG_0LF1LE_1RF1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LG_1LE1RC_0LF1LE_1RF1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6187_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0RG_1LE0RF_1LA0LE_0LA0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LC_1LC0LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6187_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LC_1LE0LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6187_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD1LE_0LC1LE_1RF1LG_---0LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
