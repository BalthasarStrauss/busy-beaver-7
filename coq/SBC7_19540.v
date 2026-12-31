(* SBC7_19540.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19540) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19540_00 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LG0LD_0LE0LA_1RF0LA_0RA0RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19540_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LG0LD_0LE0LA_1RF0LA_0RA0RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19540_02 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LG0LD_0LE0RE_1RF0LA_0RA0RF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19540_03 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LG0LD_0LE1LB_1RF0LA_0RA0RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19540_04 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LG0LD_0LE1RD_1RF0LA_0RA0RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_19540_05 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RB1LD_1LA0RG_1RC0RF_---0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_19540_06 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RG0LD_0LE0LA_1RF0LA_0RG---_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19540_07 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19540_08 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0LD_1RE0LA_0RB---_0RG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19540_09 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0RA_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19540_10 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0RA_1RE0LA_0RB---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19540_11 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0RA_1RE0LA_0RB---_0RG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19540_12 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LD0RA_1RE0LA_0RB---_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19540_13 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19540_14 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
