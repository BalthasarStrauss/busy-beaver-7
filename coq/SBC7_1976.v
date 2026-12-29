(* SBC7_1976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1LE1RB_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1RE1RB_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1976_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE1LF_0LA1RC_1RB0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1976_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE1LF_0LF1RC_1RB0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1LE1RF_1RD1LE_1RA0RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1LE1RF_1RD1LE_1RA0RD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1LE1RF_1RD1LE_1RA0RD_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1976_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RD_0LE1RG_0LF1LE_1RC1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1976_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_0LE1RG_0LF1LE_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1976_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_1LE1LC_1RF1LE_0LB1RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1976_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_1LE1RG_0RF1LE_0LB1LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1976_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_1LE1RG_1RF1LE_0LB1LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1976_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_1LE1RG_1RF1LE_0LB1RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1LE1RF_1RD1LC_1RA0RD_0LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1976_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1LE1RF_1RD1LE_1RA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
