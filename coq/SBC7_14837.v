(* SBC7_14837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14837_00 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RG_0LA0RB_1LF---_1RF0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14837_01 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RG_0LA1RE_0LF---_0LB0RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14837_02 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RG_1LE---_0RF1RB_0RC0LA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14837_03 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RG_1LE---_0RF1RB_0RC0LA_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14837_04 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD---_1LE0RG_1LA0LF_0LA0RB_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14837_05 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD---_1LE0RG_1LA0LF_0LA0RB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14837_06 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD---_1LE0RG_1LA0LF_0LA0RB_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14837_07 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD---_1LE0RG_1LA0LF_0LA0RB_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14837_08 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD0LE_1LC0RG_0RF1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14837_09 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1LF_0LA0RB_0LC---_0RF1RG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14837_10 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1LF_0LA0RB_0LC1RG_0RE---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14837_11 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1LF_0LA0RB_0LC1RG_0RE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_14837_12 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_0LA0LD_0RF---_1RG1LG_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14837_13 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_0LA0LG_1LF---_0RB0RD_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14837_14 : ~halts (TM_from_str "1RB0RE_0RC0LC_1LD1RA_0LA0RF_0LC---_0RA0LG_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
