(* SBC7_6656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_00 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_0LF0RF_1RA1RB_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_01 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_0LF0RF_1RA1RD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_0RF0RF_1RA1RC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_03 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_0RF0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_04 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_0RF0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_0RF0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_06 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_10 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_11 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6656_12 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6656_13 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6656_14 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LD_0LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
