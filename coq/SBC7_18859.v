(* SBC7_18859.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18859) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18859_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB1LG_1RC1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_01 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB1RG_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_02 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD1RG_1LB1RE_1LF1RB_1LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_03 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD0RG_1LE0LB_1RC1RF_0RG1LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_04 : ~halts (TM_from_str "1RB0RB_0RC0LF_0LD1LG_1LE1RA_1RE0RF_1RA1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_05 : ~halts (TM_from_str "1RB0RB_0RC0LF_0RD---_1LE1RF_0LF1RB_1RG1LE_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18859_06 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD0RE_1LE0LE_1RA0RD_0RE1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_07 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RE_0LE0RA_1RF0LB_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18859_08 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_0LE0RG_---1RF_1LB0LD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18859_09 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_0LE0RG_---1RF_1LB0LD_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18859_10 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_1LE0RE_1RC0LF_1LB1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18859_11 : ~halts (TM_from_str "1RB0RB_0RC0LF_1RD0LA_1LE0RE_1RC0LF_1LB1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_12 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD0RF_1LE---_1RC1LF_1RA0RG_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_13 : ~halts (TM_from_str "1RB0RB_0RC0LG_0LD0RG_1LE---_1RC1LF_0RC0RB_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18859_14 : ~halts (TM_from_str "1RB0RB_0RC0LG_0RD0LA_1LE1RF_0LF---_1RC1LA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
