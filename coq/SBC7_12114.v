(* SBC7_12114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12114_00 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_1RC0LE_0LA1LE_1RD0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12114_01 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RF_1RC0LE_0LA1LE_1RD0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12114_02 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LC_1LE1LF_1LC0RA_1RE0RG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12114_03 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RA_1LE1RE_0LF0LF_1RG1LD_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12114_04 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA0RC_0LG---_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12114_05 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA0RC_1LA0LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12114_06 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LA1LA_0LG0RC_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12114_07 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LF0RC_1RC0LG_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12114_08 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LF0RC_1RC0LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12114_09 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RB_1LE0RA_0LF0RC_1RC0LG_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12114_10 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RF_1LE0RA_0LF0RC_1RC0LG_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12114_11 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RF_1LE0RA_0LF0RC_1RC0LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12114_12 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RF_1LE0RA_0LF0RC_1RC0LG_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12114_13 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0RG_1LE0LD_0LF1LE_1RG1RC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_12114_14 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1LA_1LE0RA_0LA0LF_0LG0RB_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
