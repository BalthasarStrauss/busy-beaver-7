(* SBC7_11418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11418_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD---_0RG1LE_0RA1LA_1RE1LG_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11418_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_1LD0LC_0RC1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11418_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_1LD0LC_0RG1RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11418_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_1LD0LE_0RC1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11418_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RE_0RG0LC_1RF---_1LB0LA_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11418_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RE_1LB0LD_1LA0RG_1LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LE_1RB0RD_1RA0LG_1RA0LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11418_06 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RE_1LB0LD_1RC0RG_1LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD0LE_1RB0RD_1LC0LG_1RA0LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11418_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RC_1LE0RB_0LG0LB_0RE0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11418_08 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RC_1LE0RB_0LG0LB_1LE0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_11418_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RC_1LE0RB_0LG0LB_1LE0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_11418_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RF_1LE0RB_0RA0LB_1LE1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11418_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1LE_0RE0LB_1LF0RF_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD1RE_0LE0RB_1RF0LF_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11418_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1RF_0LE0LA_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11418_13 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1RF_0LE0LE_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11418_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1RF_0LE0RA_0LA1LE_0RB0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
