(* SBC7_5495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LA_1RE1RG_0LB1LE_0LE---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_01 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LA_1RE1RG_0LB1LE_1LD---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_02 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LC_1LE1RG_0LB0LA_0LF1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_03 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0LD_1LE1RG_0LB0RC_1LA---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_04 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RA_0RE0LG_0LF---_1LC1LD_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_05 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RA_0RE0LG_0LF---_1LC1LD_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_06 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RA_0RE0LG_0LF---_1LC1LD_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_07 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RA_0RE0LG_0LF---_1LC1LD_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_08 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD0RA_0RE0LG_0LF---_1LC1LG_1LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5495_09 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LE_1LE1RG_0LB1RF_0LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_10 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LG_1LE1RB_0LB0RF_1LE0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5495_11 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD1LG_1LE1RB_0LB0RF_1LE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5495_12 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RB_1RG0LE_0LA1LE_0LD0RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5495_13 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RF_1RG0LE_0LA1LE_0RE0RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5495_14 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD0LF_1LC1RE_1RD---_1RA1LF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.
