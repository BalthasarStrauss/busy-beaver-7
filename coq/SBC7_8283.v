(* SBC7_8283.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8283) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8283_00 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_0LG1LE_0RF0RG_0LG0RC_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8283_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_0LG1LE_0RF0RG_0RD0RC_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_8283_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_0LG1LE_0RF0RG_1LC0RC_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8283_03 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_1LF0RC_0RD0RG_0LA0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=010101 d1a=0101 *)
Lemma sbc7_8283_04 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_1LF0RC_0RF0RA_1LC1RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_05 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_06 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_07 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_08 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_09 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_10 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_11 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_12 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_13 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8283_14 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0RA_1LC0RB_0RG0RE_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
