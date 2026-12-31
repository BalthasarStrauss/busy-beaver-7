(* SBC7_16945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16945_00 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0LA_0RD1LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0LC_0RD1LG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_02 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0LF_0RD1LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0LG_0RD1LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16945_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0RD_1LA0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_05 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0RD_1LA0LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_06 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0RD_1RG0LG_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16945_07 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_08 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1LE_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_09 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF0RG_0RD1LE_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16945_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF1RG_0RD1LE_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_11 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_1LA0LF_0RD0LG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16945_12 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_1LA0LF_0RD0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16945_13 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_1LA0LF_0RD0LG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16945_14 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_1LA0LF_0RD1LG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
