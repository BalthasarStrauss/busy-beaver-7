(* SBC7_5676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5676_00 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD---_1LE1RF_0LB1LE_1RG0RA_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5676_01 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD---_1LE1RF_0LB1LE_1RG0RA_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5676_02 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_1RE---_1LF0RB_1LB0LG_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [0;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5676_03 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_1RE0LG_1LF0RB_1LB1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [0;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5676_04 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RC_0RE0RA_0RF1LG_1LA---_1LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5676_05 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RC_0RE0RA_0RF1LG_1LA---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5676_06 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RC_0RE0RA_1LF0LD_1LB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5676_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RC_0RE0RA_1LF1LF_1LB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5676_08 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RC_0RE0RA_1LF1LF_1LB0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5676_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RG_1LB1RF_1LD1LD_---0RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5676_10 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RE_0RE1LG_1LF1RC_0LC0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5676_11 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD---_1LF1RE_0RD0RA_1RG1LF_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5676_12 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD---_1RA0RE_1LA1RA_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5676_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD---_1RA1RE_1LB0LA_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_5676_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD---_1RG0LE_1LF1LA_0LF1LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
