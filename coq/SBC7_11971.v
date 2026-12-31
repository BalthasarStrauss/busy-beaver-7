(* SBC7_11971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11971_00 : ~halts (TM_from_str "1RB1RF_0RC1LF_0RD0RB_1RE1RA_0LA1LA_1RG0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11971_01 : ~halts (TM_from_str "1RB1RF_0RC1LF_0RD0RB_1RE1RA_0LA1LA_1RG0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11971_02 : ~halts (TM_from_str "1RB1RF_0RC1LF_0RD0RB_1RE1RA_0LA1LA_1RG0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_03 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD---_1RE1LG_1RG1LA_1RD0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_04 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_0LE---_1RB0LB_0LE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_05 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_0LE---_1RB0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11971_06 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_0LE---_1RF0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_07 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_0LE---_1RF0LF_0RC0RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11971_08 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_0RE0LB_0LA1LF_0LD0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_09 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_0RE0RB_---1LF_0LG0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_10 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_1RD1LE_---0RB_0LG0RE_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_11 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RA_1RE0RB_---1LD_0LG0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11971_12 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RD_0LE0LE_1RA1LC_0RD0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_13 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RG_0LE0RB_1RB1LA_---0LE_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11971_14 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LD1RG_0LE0RB_1RB1LA_---0LE_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
