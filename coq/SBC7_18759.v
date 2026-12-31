(* SBC7_18759.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18759) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18759_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE---_0RF1RF_0LA0RB_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18759_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0LA_0RF1RF_0LA0RB_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18759_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0LE_0RF1RF_0LA0RB_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18759_03 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RF_1RG1RF_0LA0RB_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18759_04 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_0LE0RG_0RF1RF_0LA0RB_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18759_05 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RE_1RE0LC_1LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18759_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RG_0LE1RA_0RF1RF_0LA0RA_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18759_07 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RG_0RE1RA_0RF1LF_0LA0RA_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18759_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_---0LF_0LA0LG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18759_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_---0LF_0LA0LG_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18759_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_---0LF_0LA1LD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18759_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_---0LF_0LA1LD_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18759_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_---0LF_0LA1RF_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18759_13 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_---0LF_0LA1RF_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18759_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LA0LF_0LA1RE_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
