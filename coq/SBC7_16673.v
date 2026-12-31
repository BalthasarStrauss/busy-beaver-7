(* SBC7_16673.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16673) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16673_00 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LG_1LE1RF_0LF---_1RB0LC_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_16673_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RA_1LB1RE_1LF1RC_1RA0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=01111 d1a=011 *)
Lemma sbc7_16673_02 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RA_1LB1RE_1LF1RC_1RE0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1] [1] [0;1;0;1;1] [0;1;1;1;1] [1;1;1;0;0] [0;1;1] [0;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16673_03 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RA_1LE1RA_0LF---_1LC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_16673_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RE_1LE0RA_0LF---_0LG0LC_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G A [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16673_05 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RE_1LE1RA_0LF---_0RB0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16673_06 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RE_1LE1RA_0LF---_1RB0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16673_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0RE_1LE1RA_0LF---_1RC0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16673_08 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD1RE_1LE1RA_0LF---_1LG0LC_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_16673_09 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD1RG_1LE1RA_0LE0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16673_10 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_0LF0LE_1RD0LB_1RA0RC_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16673_11 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_0RF1RE_1RG1LF_0LA0LE_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16673_12 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_1LF0LE_0RC0LB_1RG0RD_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16673_13 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_1RF0LE_0LD1RB_1RA0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16673_14 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_1RF0LE_1LD1RC_1RA0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
