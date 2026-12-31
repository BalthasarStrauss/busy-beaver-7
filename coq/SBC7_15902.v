(* SBC7_15902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RD1RD_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15902_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RD1RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RD1RE_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RD1RG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15902_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE0LC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15902_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE0LE_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15902_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE0RE_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_15902_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE1RB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E D [0] [0] [1;0;1;0] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LA1RG_0RE1RD_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15902_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RD_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15902_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1RG_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF1LB_0RD0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF1LG_0RD0LG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF1LG_0RD0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15902_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RB_0LF1LG_0RD0LG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
