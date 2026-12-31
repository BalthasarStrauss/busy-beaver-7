(* SBC7_8367.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8367) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8367_00 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF---_1RD0LG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8367_01 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF---_1RD0LG_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8367_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF0LG_1RD0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8367_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF0LG_1RD0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8367_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF0LG_1RD1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8367_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE0RA_1LF0LG_1RF0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8367_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_0LE1LG_1LF1RB_1RF0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8367_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_1LE0RA_0RF---_1RD0LG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8367_08 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LA_1LE0RA_0RF---_1RD0LG_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8367_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LG_0LE0RA_1LF---_1RD0LC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=11 *)
Lemma sbc7_8367_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LG_1LE1RC_0LF0RE_1LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD0RG_1RE1LC_0RF0LE_1RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=11 *)
Lemma sbc7_8367_11 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LG_1LE1RC_0LF1LA_1LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD0RG_1RE1LC_0RF1RA_1RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11 *)
Lemma sbc7_8367_12 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0LG_1LE1RC_0LF1RC_1LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD0RG_1RE1LC_0RF1LC_1RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8367_13 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0RG_1LE0RF_0LA0LA_---0LG_1RC1RA") c0.
Proof. solve_sbc7_vm 25000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8367_14 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD0RG_1LE1RF_0LA0LA_---0RD_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.
