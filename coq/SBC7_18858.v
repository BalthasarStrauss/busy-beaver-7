(* SBC7_18858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_0RD0LA_1LE1RF_0LF---_1RC1LG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18858_01 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LA0RD_0LG1LE_1RE0RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_02 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LA0RF_0LG1LE_1RC0RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_03 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LA0RF_0LG1LE_1RC1RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_04 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LA0RF_0LG1LE_1RE0RF_1RA1LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_05 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LA0RG_0LF1LE_1RC0RF_0RG1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_06 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LA1LG_0LG1LE_1RF1LA_1RA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18858_07 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LB_0RE0RG_1LF1RC_0LB0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18858_08 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RF_0RE0LG_1LF1RC_0LB---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_09 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RG_1LE1RF_1LA0LE_0RC1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18858_10 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD0LA_1LA1RG_1LF0RE_0LG---_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18858_11 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB1LG_1RC0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18858_12 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB1LG_1RC0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18858_13 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB1LG_1RC0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18858_14 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1LB0RF_1LB1LG_1RC0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
