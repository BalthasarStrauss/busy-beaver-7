(* SBC7_6445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_00 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF0RG_0LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_01 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC---_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6445_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC---_0LF1LE_1RG1RB_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6445_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1LD_1RF1LC_1RE1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6445_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1RB_0LF1LE_0RG1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6445_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1RB_0LF1LE_1RG1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1RF_0LF1LE_0RG1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LD0LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_1LC0LC_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_1LC0LG_0LF1LE_1RF1RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_1LC0RG_0LF1LE_1RF1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_12 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_1LC1LC_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_1LC1LG_0LF1LE_1RF1RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6445_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_1LC1LG_0LF1LE_1RF1RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
