(* SBC7_6499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6499_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RA0LE_0RD0LF_1RC0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6499_01 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RF0LE_1RG0LC_1RA1RA_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6499_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_0LB0RF_1RA1RF_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6499_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_0LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_04 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_0RF0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_05 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_0RF0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_0RF0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6499_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6499_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_09 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_10 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_11 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_13 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1LG0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6499_14 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1RF0RF_1RA1RC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
