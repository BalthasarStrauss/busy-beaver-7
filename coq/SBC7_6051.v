(* SBC7_6051.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6051) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RG_1LB0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RG_1LB0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_02 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RG_1LB0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RG_1LG0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RG_1LG0RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LF1LE_1LB0RG_1LG0RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6051_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_0LF0RB_0RC---_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6051_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_0LF0RB_0RC---_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6051_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_0LF0RB_1RD---_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6051_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RB_1RC---_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6051_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RB_1RC---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_6051_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RB_1RC---_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_12 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RF_1RC---_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_13 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RF_1RC---_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6051_14 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RF_1RC---_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.
