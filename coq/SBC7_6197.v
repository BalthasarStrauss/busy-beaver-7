(* SBC7_6197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6197_00 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6197_01 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA1RG_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_6197_02 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA1RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6197_03 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA1RG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6197_04 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB0LD_1LE1RB_1LF0LD_1RG0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6197_05 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LB0LD_1LE1RG_1RF0LC_0RA1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_6197_06 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LC_0LE0LG_0RF0LE_1RA---_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_6197_07 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0LA_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_6197_08 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0LA_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_6197_09 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0LA_1LF1LG_1RA0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6197_10 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0RA_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6197_11 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0RA_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6197_12 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0RA_1LF1LG_1RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=010011 d1a=01 *)
Lemma sbc7_6197_13 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC0RB_1LF0LG_1RA0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_6197_14 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LE_0RC1LG_1LF0RA_1RA0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
