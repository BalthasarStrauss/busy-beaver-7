(* SBC7_855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1LB_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1LB_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1LC_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1LD_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1LD_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1LE_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RA_0RG0LD_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RB_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RB_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RC_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RD_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RD_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_855_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RF_0RG1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LD_1RE0LE_0RB0LA_0RG1RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_855_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LD_1RE0LE_0RB0LA_0RG1RE_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
