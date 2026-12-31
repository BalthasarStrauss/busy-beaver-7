(* SBC7_17346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17346_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RF0LE_1LD0LE_0RC1LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17346_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_0RF0LE_1LD0LE_0RC1LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17346_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17346_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17346_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17346_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17346_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17346_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RE0LD_1LB0RA_0RC0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17346_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LB0LC_0RC1LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17346_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RF0LE_1LD1RC_0RC1LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_17346_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1LC_1RF1LE_1RA0LC_---0RE_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17346_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RA_1LE1LE_0LA0LD_0RC0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17346_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RD_0RB0LE_0LG1LA_0LA---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17346_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RD_0RB0LE_0LG1LA_0LD---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17346_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RD_0RB0LE_0LG1LA_1RC---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
