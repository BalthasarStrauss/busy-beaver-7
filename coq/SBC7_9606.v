(* SBC7_9606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9606_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_1LE0RE_0LF0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9606_01 : ~halts (TM_from_str "1RB1LE_1RC0RC_0LD1RF_0RB1LE_0LF0LA_1RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_9606_02 : ~halts (TM_from_str "1RB1LE_1RC0RC_0LD1RF_0RB1LE_0LF0LA_1RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9606_03 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RA_1RD0LF_0RD0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9606_04 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RA_1RD0LF_1LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9606_05 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RA_1RD0LF_1LE0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9606_06 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RA_1RD1LF_1RC1LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9606_07 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RF_1RD1LB_0RG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_9606_08 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RF_1RD1LB_1RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9606_09 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RF_1RD1LB_1RG---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9606_10 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1RF_0LE1LB_0LF0LA_1RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9606_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RD_1RC1RA_1LG1RF_---0RE_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_9606_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RD_1RC1RA_1LG1RF_---1RE_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_9606_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1LF_0RF0LA_0RE0LC_---1RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_9606_14 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1LG_0RG0LA_0RE0LF_1LD0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.
