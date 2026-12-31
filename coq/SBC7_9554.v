(* SBC7_9554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF0LG_1RE0LA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011111 d1a=011 *)
Lemma sbc7_9554_01 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF0LG_1RE0LA_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;1;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_02 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF0LG_1RE0LA_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_03 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF1LG_0LA0LA_0RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_04 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_0LF1LG_1RE0LA_0RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_05 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_1LF0LG_1RD1RD_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_06 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_1LF0LG_1RD1RE_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_07 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_1LF0LG_1RE1RD_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_9554_08 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RB_1LE1RA_1LF0LG_1RE1RE_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_9554_09 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RC_1LE1RG_0LF0RA_0LA1LE_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_9554_10 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RC_1LE1RG_0LF0RA_0LA1RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9554_11 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RF_1LE1RA_0LF0LG_1RC0LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9554_12 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RF_1LE1RA_0LF1LG_1RC0LA_0RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101111 d1a=1011 *)
Lemma sbc7_9554_13 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RF_1LE1RA_1LF0LG_1RC1RD_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [0;0;1;0;0;1] [1;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9554_14 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0RG_1LE1RA_0LF1RF_1RE0LA_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.
