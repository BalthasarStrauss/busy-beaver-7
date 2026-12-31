(* SBC7_18886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_00 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1LE_1LE1RG_0LF0RB_1RC0LC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_01 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1LE_1LE1RG_0LF0RB_1RC0LC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_02 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1LE_1LE1RG_0LF0RB_1RC0LC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_03 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1LE_1LE1RG_0LF1RB_1RC0LC_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_04 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1LE_1LE1RG_0LF1RB_1RC0LC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_05 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1LE_1LE1RG_0LF1RB_1RC0LC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18886_06 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RB_1LE0RF_1RA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18886_07 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0RB_1LE0RF_1RC0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_08 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LE_1LA0LE_0LF0RG_1RC0LC_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18886_09 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LE_1LA0LE_0LF0RG_1RC0LC_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18886_10 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LF_1RE0RD_1LC1RG_1RC0LE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18886_11 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LF_1RE0RD_1LC1RG_1RC0LE_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18886_12 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RB_1LE0RF_1RA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18886_13 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RB_1LE0RF_1RC0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18886_14 : ~halts (TM_from_str "1RB0RC_0LA0LB_0RD---_1RE0RC_0LF1RA_1LG1RF_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
