(* SBC7_2009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2009_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB---_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB---_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB---_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2009_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2009_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2009_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RB1RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2009_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LB_1RE1RG_1RB0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2009_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1LE1RA_0RE1RF_0LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1LE1RA_0RE1RF_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2009_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1LE1RF_0RD---_1RG0RE_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2009_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LC_1RE---_1RG0RF_0RB---_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
