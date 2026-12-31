(* SBC7_18895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18895_00 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RB1RD_1LE---_1RA0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18895_01 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LC1RD_---1RF_1RB1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_02 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE1LD_0LE---_1LA0LA_1RG0LA_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_03 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE1LD_0LE---_1LA0LA_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_04 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE1LD_0LE---_1LA0LA_1RG1RD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18895_05 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RF1RD_0LE1RA_---1LB_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18895_06 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LA0RD_1LE---_0LF1RA_0RG1LB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18895_07 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LA0RD_1LE---_0RF1LB_1RG1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18895_08 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LA1RD_1LE---_1RG0LF_0RE1LB_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_09 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RF1RD_1LE---_0LC0LE_1LA0RG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_10 : ~halts (TM_from_str "1RB0RC_0LC0RG_0RF1RD_1LE---_0LC0LE_1LA0RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18895_11 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1LB_0RE0RB_1LF1RC_0LC1RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18895_12 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1LB_0RE0RF_1LF1RC_0LC1RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_13 : ~halts (TM_from_str "1RB0RC_0LC1LA_0RF1LD_0LE0RA_1RC0RG_1LA1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18895_14 : ~halts (TM_from_str "1RB0RC_0LC1LB_0RF1RD_1LE---_1RF0LB_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
