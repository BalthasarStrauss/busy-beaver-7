(* SBC7_15690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RE_1RF0RG_0RC1LE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_01 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RE_1RF0RG_1RA1LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_02 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RE_1RF0RG_1RA1LE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0LD0RB_1RG0RE_1RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_04 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0LD1RD_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15690_05 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0LC_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15690_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0LD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15690_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15690_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_0LF1LC_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15690_09 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_1LC0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15690_10 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1LE_0RG0LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_15690_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1RB_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E F [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1RC_0LG0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15690_13 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1RG_0LG0LA_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15690_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RF0RG_0LA1LC_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
