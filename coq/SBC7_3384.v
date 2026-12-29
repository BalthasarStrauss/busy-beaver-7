(* SBC7_3384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_3384_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LE_1RE1LD_0RG---_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_3384_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LE_1RE1LD_0RG---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_3384_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LE_1RE1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [0;1;0;1;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_3384_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LE_1RE1LD_1RG0RB_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_3384_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LG_0RC1LD_1RC---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_3384_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LG_0RC1LD_1RC---_1RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_3384_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LG_0RC1LD_1RC---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_3384_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0LG_1LA1LD_1RC---_1RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RB_0RC1LD_0LG---_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RB_0RC1LD_0LG0RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RB_0RC1LG_1LC0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RC_0RC1LD_1LF0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RE_0RC1LD_0LG---_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RF_0RC1LD_1LC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3384_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA0RF_0RC1LG_0LC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
