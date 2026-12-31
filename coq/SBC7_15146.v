(* SBC7_15146.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15146) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15146_00 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0LA_0RD1RE_1LF0RB_---0LG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_01 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE---_1RB0LF_0RC1RD_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15146_02 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_0LE---_1RF0LF_0RC1RD_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_03 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RA_1RE1RF_0RC1LF_---0LA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15146_04 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_0RF0LB_0LA0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_05 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_1RB0LF_0RC1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_06 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE---_1RF0LB_0RC0LA_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_07 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RE_0LE0RA_1RB0RF_0LC---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15146_08 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1RF_0LE1RD_0LF0RD_1RA1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_09 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD1RA_1RE0LA_1RF0LE_1LD---_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15146_10 : ~halts (TM_from_str "1RB0RG_0RC1LB_0LD1RA_0RE1RF_1LF1LB_0LA---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15146_11 : ~halts (TM_from_str "1RB0RG_0RC1LB_0LD1RA_0RE1RF_1LF1RA_0LA---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15146_12 : ~halts (TM_from_str "1RB0RG_0RC1LB_0LD1RA_0RE1RF_1LF1RG_0LA---_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_13 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD1RA_0LE---_1RF0LF_0RC1RD_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15146_14 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD1RA_1RE1RF_0RC1LF_---0LA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
