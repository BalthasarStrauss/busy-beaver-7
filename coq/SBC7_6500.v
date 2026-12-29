(* SBC7_6500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1RF0RF_1RA1RC_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_01 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0LD0RF_1RA0RB_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6500_04 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0RA1LF_1RA0RE_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6500_05 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0RA1LF_1RA0RE_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6500_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0RA1LF_1RA0RE_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6500_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1RD_0RA1LF_1RA0RE_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_6500_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LB_1LF0RA_1RA1LC_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G G (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_6500_09 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LD_1LF0RA_1RA1LC_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G G (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_10 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LE_0RF1LA_1RA1RC_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_11 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LE_0RF1LA_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LE_0RF1LC_1RA1RC_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_13 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LE_0RF1LC_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6500_14 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC0LE_0RF1LE_1RA1RC_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
