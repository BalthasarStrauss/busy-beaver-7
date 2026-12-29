(* SBC7_2477.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2477) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_00 : ~halts (TM_from_str "1RB0LD_0LC---_1RD0RB_1RE1LG_1LF0LG_1RC0RD_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2477_01 : ~halts (TM_from_str "1RB0LD_0LC---_1RD0RC_1LE1RG_1RC1LF_0LD0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2477_02 : ~halts (TM_from_str "1RB0LD_0LC---_1RD0RC_1LE1RG_1RC1LF_0LD0RE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2477_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RD0RC_1LE1RG_1RC1LF_0LD1LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2477_04 : ~halts (TM_from_str "1RB0LD_0LC---_1RD0RC_1LE1RG_1RC1LF_1RE0LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_05 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE0LB_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_06 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_07 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_08 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_09 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE0LD_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_10 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE1LF_1LC1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_11 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE1LF_1LC1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_12 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE1LF_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2477_13 : ~halts (TM_from_str "1RB0LD_0LC---_1RD1RD_0RE1RF_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2477_14 : ~halts (TM_from_str "1RB0LD_0LC---_1RE0LD_0LB1LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
