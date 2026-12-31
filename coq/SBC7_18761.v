(* SBC7_18761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_1RG0LF_0LA0LG_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18761_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_1RG0LF_0LA1LD_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_1RG0LF_0LA1LD_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18761_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_1RG0LF_0LA1RF_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_1RG0LF_0LA1RF_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18761_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE0RA_1RF0LF_0LG0RB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18761_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA0LE_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18761_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA0LG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA0LG_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18761_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA1LD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA1LD_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18761_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA1RF_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RC0LF_0LA1RF_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18761_13 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RG0LF_0LA0LE_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18761_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RG0LF_0LA0LG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.
