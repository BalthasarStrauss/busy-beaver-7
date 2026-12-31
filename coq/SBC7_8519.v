(* SBC7_8519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RB_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_01 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RB_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_02 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RB_1RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_03 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RG_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_8519_04 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF0RG_0LA0RG_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_8519_05 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1LB_0LA0LG_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_8519_06 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1LB_0LA0LG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_8519_07 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1LB_0LA0LG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=001 *)
Lemma sbc7_8519_08 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1LB_0LA1LG_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_09 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1RG_0LA0LE_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_10 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1RG_0LA0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_11 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1RG_0LA0RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1RG_0LA0RB_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_13 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1RG_0LA0RB_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8519_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RF_1LE1RA_0LF1RG_0LA0RB_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
