(* SBC7_18856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18856_00 : ~halts (TM_from_str "1RB0RB_0LC1RG_---1RD_1LE0LB_0LF1LE_1RF1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18856_01 : ~halts (TM_from_str "1RB0RB_0LC1RG_---1RD_1LE0LD_0LF1LE_1RF1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18856_02 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LD1RC_1RE0LC_1LB1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18856_03 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LE0RD_1LB0RF_1RD0LC_1LA---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18856_04 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LE0RD_1LB1RF_1RD0LC_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18856_05 : ~halts (TM_from_str "1RB0RB_0RC---_0LD0RF_1LE0RB_0LG1RC_1RE0RD_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18856_06 : ~halts (TM_from_str "1RB0RB_0RC---_0LD1RA_1RE0LF_0LE1RF_0RG1LC_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18856_07 : ~halts (TM_from_str "1RB0RB_0RC---_0LD1RG_0RE1LF_1LF1LB_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18856_08 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1RD_1RE0LE_0RF1LG_1LG1LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18856_09 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LG_0LE0RA_1RF0LF_0RC1LD_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18856_10 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RF0LF_0LG1LD_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18856_11 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC0LG_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18856_12 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18856_13 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC1RG_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18856_14 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RF0LF_0RG1LD_1LD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
