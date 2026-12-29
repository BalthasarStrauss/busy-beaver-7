(* SBC7_2475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2475_00 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2475_01 : ~halts (TM_from_str "1RB0LD_0LC---_1LG1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_2475_02 : ~halts (TM_from_str "1RB0LD_0LC---_1RA0LD_1LE1LC_1RF1RE_1RG0LE_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2475_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RA0LD_1LE1LC_1RF1RE_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_2475_04 : ~halts (TM_from_str "1RB0LD_0LC---_1RA0LD_1RE1LG_0RF1RF_1RA0RE_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_2475_05 : ~halts (TM_from_str "1RB0LD_0LC---_1RA0LD_1RE1LG_1RF0RF_1RA0RE_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2475_06 : ~halts (TM_from_str "1RB0LD_0LC---_1RA1LC_0LE1LD_1RE1RF_0RC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2475_07 : ~halts (TM_from_str "1RB0LD_0LC---_1RB1RD_0RE0LB_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2475_08 : ~halts (TM_from_str "1RB0LD_0LC---_1RB1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2475_09 : ~halts (TM_from_str "1RB0LD_0LC---_1RB1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2475_10 : ~halts (TM_from_str "1RB0LD_0LC---_1RC0LD_1LE1LC_1RF1RE_1RG0LE_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_2475_11 : ~halts (TM_from_str "1RB0LD_0LC---_1RC0LD_1LE1LC_1RF1RE_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_2475_12 : ~halts (TM_from_str "1RB0LD_0LC---_1RC0LD_1RE1LG_0RF1RF_1RA0RE_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_2475_13 : ~halts (TM_from_str "1RB0LD_0LC---_1RC0LD_1RE1LG_1RF0RF_1RA0RE_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2475_14 : ~halts (TM_from_str "1RB0LD_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
