(* SBC7_6892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6892_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD1LA_1LE1RB_0LB0RA_0LD---_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6892_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_1LA1LE_0LE0LF_1LC0RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_1RA1RE_0RE0RF_1RC0LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6892_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1RA0LE_0LF1RB_1LD0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=111011 d1a=111 *)
Lemma sbc7_6892_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1RE1LE_1RA0LC_1RD1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [1;1;1;0;1;1] [0;1;1;0;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6892_04 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LF_1RF0LE_1RG0LC_0RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=011 *)
Lemma sbc7_6892_05 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_---0LE_1LD1LF_0LA1RG_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6892_06 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6892_07 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0LF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6892_08 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6892_09 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6892_10 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE0LE_1LB0LC_0RC1LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6892_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0LE1LE_1LB0LE_0RC1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6892_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RC0LE_1LB0LE_0RC0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6892_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6892_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
