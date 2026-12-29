(* SBC7_7418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_00 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0LF_1LC1RF_0RG0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_01 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0LF_1RC1RF_0RG0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_02 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LC1RF_0RG0LA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_03 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LC1RF_0RG0RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_04 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LC1RF_0RG0RC_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_05 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LC1RF_0RG1RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_06 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LC1RF_0RG1RD_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_07 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LF1RG_0LA0RD_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7418_08 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LF1RG_0LA0RD_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_09 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_10 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7418_11 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE1LE_1LC1RF_0RG0RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7418_12 : ~halts (TM_from_str "1RB1LC_0LC---_0LA1RD_0RE1LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_7418_13 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1LC_0RE0LA_1RF0LG_0RG1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_7418_14 : ~halts (TM_from_str "1RB1LC_0LC---_0LD1LC_0RE0LA_1RF0RC_0RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
