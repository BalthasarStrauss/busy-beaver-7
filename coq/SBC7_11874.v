(* SBC7_11874.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11874) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11874_00 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RA1LE_0RA0LC_1RE0RG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11874_01 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RA1LE_0RA0LC_1RE0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11874_02 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RG1LE_0LC0RF_0RG0LE_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11874_03 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RG1LE_0LC0RF_0RG0LE_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_0LE1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_05 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_0RB1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_06 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_0RC1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_07 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_0RE1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_08 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_1LC1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11874_09 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_1LC1LG_1RF0RE_1RG0RD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_10 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_1RA1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11874_11 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_1RE1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11874_12 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0RD_0LC0LF_1LA0RG_1RG1LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11874_13 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0RD_0LC0LF_1LD0RG_1RG1LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11874_14 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_0LC0LG_0RA0LE_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
