(* SBC7_601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_601_00 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0RD_1RE1RD_1LF0RB_1LA0LG_1LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_601_01 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LA0RE_1RF0RD_1LD1RG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_601_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LA0RE_1RF1RB_1LD1RG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_601_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LA0RE_1RF1RB_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_601_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LB0RA_1LE1RF_0RG0RE_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_601_05 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LE0RA_1LF1RF_0RG0LB_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_601_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0LE1RD_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_601_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LA0RD_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_601_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LA0RE_1RF1RB_1LD1RG_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_601_09 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LA0RE_1RF1RB_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_601_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LE0RA_0RC1RF_0RG0RC_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_601_11 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LE0RA_0RC1RF_0RG0RC_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_601_12 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_0RG1RC_0RC0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_601_13 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_1RC1RF_0RG0LD_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_601_14 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1RE0RD_1LC0RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
