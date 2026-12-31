(* SBC7_10607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10607_00 : ~halts (TM_from_str "1RB1RB_0LC---_1RC0LD_1RE1LG_0RF1RF_1RA0RE_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=11 *)
Lemma sbc7_10607_01 : ~halts (TM_from_str "1RB1RB_0LC---_1RC0LD_1RE1LG_1RF0RF_1RA0RE_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10607_02 : ~halts (TM_from_str "1RB1RB_0LC---_1RD0LD_0RE1LF_1LB1RC_0RA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10607_03 : ~halts (TM_from_str "1RB1RB_0LC---_1RD0LD_0RE1LG_1LF1RC_0LC0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10607_04 : ~halts (TM_from_str "1RB1RB_0LC---_1RD0LD_1LC1LE_0RA1RF_1LD0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10607_05 : ~halts (TM_from_str "1RB1RB_0LC---_1RD0LD_1LC1LE_0RA1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10607_06 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_0LB1LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10607_07 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_0LC1LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10607_08 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_0RB1LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10607_09 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_0RC1LC_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_10607_10 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LB1LF_0RF1RC_0RA0RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10607_11 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LC0LG_1RF0RE_0RA0RD_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10607_12 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LC0LG_1RF0RE_0RA1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10607_13 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LC0LG_1RF0RE_1RA0RD_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10607_14 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LC0LG_1RF0RE_1RA1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
