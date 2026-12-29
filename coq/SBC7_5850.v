(* SBC7_5850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5850_00 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA0LB_0RB1LC_1RA---_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_01 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA0LG_0RB1LC_1RA---_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_02 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA1LB_0RB1LC_1RA---_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_03 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA1LB_0RB1LC_1RA---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_04 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD0LG_1LA1LB_0RB1LC_1RA---_1LC1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5850_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LB_0RB1LC_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5850_06 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LB_0RB1LC_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_07 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LB_0RB1LC_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_08 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LB_0RB1LC_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_09 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LB_0RB1LC_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LD_0RB1LC_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_11 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LD_0RB1LC_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_12 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0LD_0RB1LC_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_13 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LD_1LA0RG_0RB1LC_1RA1RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5850_14 : ~halts (TM_from_str "1RB0RE_0RC0RF_0LD1LG_1LA0LB_0RB1LC_1RA1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
