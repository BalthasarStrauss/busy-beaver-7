(* SBC7_16837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16837_00 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16837_01 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16837_02 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16837_03 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16837_04 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_16837_05 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LG_1LF0LC_0RC1LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16837_06 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LG_1RA0LC_1RG---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16837_07 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE0RG_1RB0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16837_08 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE0RG_1RB0LF_0RC1LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16837_09 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE0RG_1RC0LF_0RC1LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16837_10 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE1RG_1LB1LD_0RC1RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16837_11 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16837_12 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE1RG_1RC0LF_0RC1LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16837_13 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RC_1LA0LE_---1LC_0LA0RG_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16837_14 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RE_0LE0LA_0RG1LA_0LC---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
