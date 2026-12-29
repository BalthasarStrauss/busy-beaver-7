(* SBC7_4929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_00 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0RC_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_01 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0RC_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_02 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0RD_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_03 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1LB_0RE1LG_1LG1RF_1RD0LD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_04 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1LC_0RG1LE_0LF0RA_1RD0LD_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_05 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1LD_0RE1LG_1LG1RF_1RD0LD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_06 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1RC_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_07 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1RD_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_08 : ~halts (TM_from_str "1RB0RB_0LC---_0RE0LD_1RE0LE_0RF1LG_1LC1RD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_09 : ~halts (TM_from_str "1RB0RB_0LC---_0RE0RD_1LC1RG_0RD1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_10 : ~halts (TM_from_str "1RB0RB_0LC---_0RE0RD_1RE0LE_0RF1LG_1LC1RD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_11 : ~halts (TM_from_str "1RB0RB_0LC---_0RE0RD_1RE0LE_0RF1LG_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_12 : ~halts (TM_from_str "1RB0RB_0LC---_0RE1LD_1RE0LE_0RG1LF_0LD0RA_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_13 : ~halts (TM_from_str "1RB0RB_0LC---_0RE1LD_1RE0LE_0RG1LF_0LD0RA_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4929_14 : ~halts (TM_from_str "1RB0RB_0LC---_0RF0LD_0LE0RA_1RF0LF_0RG1LD_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
