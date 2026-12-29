(* SBC7_3127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3127_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0LC_1LC---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3127_01 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LB_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3127_02 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LC_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3127_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LC_1RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_3127_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LD_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3127_05 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LD_1RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3127_06 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_0LC0LE_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3127_07 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RA_1RE0LC_1RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3127_08 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RG_0LC0LB_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3127_09 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RG_0LC0LD_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3127_10 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB0RG_0LC0LE_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3127_11 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_0RB1RF_0LC0LD_0RG---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3127_12 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LC1LD_0RA1LG_1LA---_1RG1RF_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3127_13 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LC1RD_1LA0RG_1LA0LB_1RD---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3127_14 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LC1RD_1LA0RG_1LA0LD_1RD---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
