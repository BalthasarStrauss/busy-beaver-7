(* SBC7_11836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11836_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD0RA_1LF1RE_1LF---_1RG0LD_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11836_01 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD0RE_0LE1RE_1LA0RF_1LC0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11836_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RA_1LB1LD_---1RF_0LF1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11836_03 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RA_1LB1LD_---1RF_0RA1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11836_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RA_1LB1LD_0RC0RF_1RA0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11836_05 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RE_0LA1LD_1RB0RF_1RA0RC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11836_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RE_1LA1RD_0RF1LF_0RB0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11836_07 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD1RE_1LA1RD_0RF1LF_0RB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11836_08 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD---_1RE0LF_0LF0RA_1LD1RF_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11836_09 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD---_1RE1LF_1LD0RA_0RF0LE_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_11836_10 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RA_0LE---_1LF0RD_0LA0LE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11836_11 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RE_1LE0LD_1LA0LF_0LE1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11836_12 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RF_1LC0LE_1LA1LF_1RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11836_13 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD1LD_1RE0LF_1LF0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11836_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD1RE_0LE---_0LF1RG_0LA1LF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
