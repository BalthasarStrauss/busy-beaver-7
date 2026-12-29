(* SBC7_3341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_00 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LG_1LC1RE_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LG_1RE0LC_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LG_1RE0LE_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LG_1RE1RE_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3341_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1LG_1RE1RF_0LF0RG_1LA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3341_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1RG_1LE---_1LF0RG_1LA1LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3341_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD1RG_1RE0RC_0LF1RB_1LA1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3341_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LB1RD_1RE0RF_1LA1LE_0RG1RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3341_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LB1RD_1RE0RG_1LA0LF_0LD0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3341_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LB1RD_1RE0RG_1LA0LF_1LA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3341_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LB1RD_1RE0RG_1LA0LF_1LA0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
