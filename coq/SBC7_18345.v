(* SBC7_18345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18345_00 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_---0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0LA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_02 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0LB0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_03 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18345_04 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0RB0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0RD0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0RG0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_07 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0RG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_08 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_0RG0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_09 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_1RG0RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_10 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RA_0LA1RF_1RG0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18345_11 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA1RG_1RB1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LE_1LE1RF_0LA1RG_1RB1RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_13 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA---_0LA1RG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18345_14 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LF_1LE1RA_0LA0RG_0LA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
