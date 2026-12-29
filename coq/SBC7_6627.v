(* SBC7_6627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_6627_00 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0LB_0RD1LE_1RF0LC_1RA0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_6627_01 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0LB_1RF1LE_1RF0LC_1RA0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6627_02 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0LE_0LB1RC_---1LF_1RD0LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6627_03 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0LE_1LA1RC_---1LF_1RD0LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6627_04 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0RF_---0LE_1RB1LC_0LE1LB_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_1RA0LF_---0RE_1LB1RC_0RE1RB_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6627_05 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA0RF_0RA0LE_1RB0LC_1RD---_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6627_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6627_07 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD---_0LE1RA_1RG1LF_0LE0LG_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6627_08 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD---_0LE1RA_1RG1LF_0RB0LG_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6627_09 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD0RA_0LE1RF_1LF0LC_1RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6627_10 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD0RA_0LE1RF_1LF0LC_1RC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6627_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0LE0RF_0RF0LB_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6627_12 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0LE0RF_0RF0LB_0LA0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_6627_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0LE0RF_1LF0LB_1RF0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1001 d1a=1001 *)
Lemma sbc7_6627_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0LE0RF_1LF0LB_1RF0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;0] 15000%N. Qed.
