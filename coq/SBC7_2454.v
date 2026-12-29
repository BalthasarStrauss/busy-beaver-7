(* SBC7_2454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2454_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_1RA1LD_1RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2454_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_1RA1LD_1RG---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2454_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_1RB1LD_1RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2454_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_1RB1LD_1RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2454_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_1RB1LD_1RG---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_2454_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_1LF0LE_---0LD_0LA0RG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_2454_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_1RE1LA_1RB0RE_---0RD_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_2454_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RG_1RF0LE_0RA1LE_1LD0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2454_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD---_0LE1RF_0LB1LE_0RA0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2454_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD---_0LE1RF_0LB1LE_0RA0RG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2454_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD---_0LE1RF_0LB1LE_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2454_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2454_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2454_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2454_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RB1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
