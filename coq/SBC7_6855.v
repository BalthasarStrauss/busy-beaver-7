(* SBC7_6855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---1LB_1LB1RE_1RA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---1LB_1LB1RE_1RA1RE_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---1RB_1LB1RE_1RA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_---1RB_1LB1RE_1RA1RE_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0LE0RE_1LB0RC_1RA---_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6855_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6855_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RB0LE_1LB1RD_1RA---_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
