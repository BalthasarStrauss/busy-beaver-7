(* SBC7_2890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2890_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RE_1LA0LD_1RF1RG_1RA1LE_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2890_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1LE_1LA0LD_1RG1RF_---0RE_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2890_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RE_1LA0LD_0LE0RF_1RG---_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2890_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RE_1LA0LD_0LF---_1RG0RF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2890_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RE_1LA0LD_1LE0RF_---1RG_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2890_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD---_1LE1LF_0RD0RF_0RG1RE_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2890_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RD_1LA0LE_0RF1RD_1RE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2890_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RD_1LA0LE_0RF1RD_1RF1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2890_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RE_1LA0LD_1RF1LB_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2890_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RE_1LA1LC_1RF1RD_---0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2890_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RE_1LA1LC_1RF1RD_---1RG_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2890_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RF_1LA0LE_0RC1RD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2890_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RF_1LA0LE_1LA1LA_1RG---_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2890_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RF_1LE1RE_0LB1LA_0LG0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2890_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RG_1LE0LE_1LA0RF_0RA1LE_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
