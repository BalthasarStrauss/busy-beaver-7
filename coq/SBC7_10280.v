(* SBC7_10280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10280_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD1RF_1LC1LA_0LD---_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10280_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_0LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10280_02 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10280_03 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_10280_04 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_10280_05 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10280_06 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1LG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10280_07 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_10280_08 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_10280_09 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10280_10 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_1RG1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10280_11 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LB0LD_1LE---_1RG0LF_0LD1LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_10280_12 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0LE1LF_1LD1RC_1LA---_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;1;1;1;1] [1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_10280_13 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0LE1LF_1LD1RC_1LA---_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;1;1;1;1] [1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10280_14 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0RB---_1RF1RA_0LA0LA_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
