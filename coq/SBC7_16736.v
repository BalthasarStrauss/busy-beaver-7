(* SBC7_16736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16736_00 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RF_1LA1RC_0RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16736_01 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1LF_0RA---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16736_02 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0LA---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16736_03 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0LA---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16736_04 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0LA---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16736_05 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0LA---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16736_06 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0RD---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16736_07 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0RD---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16736_08 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0RD---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16736_09 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LC_1LE0RG_1LA1RF_0RD---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16736_10 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LF_1LE0RG_1LA1RC_---1LE_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16736_11 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LC1RD_0RG0LE_---1LF_0LA1LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16736_12 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LC1RD_0RG0LE_0RF0LE_1LG---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16736_13 : ~halts (TM_from_str "1RB1RC_0RC0RE_1LD1RF_0LA0RE_0RB0LC_1RG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16736_14 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD0LE_0LB1RB_1LF---_0LG0RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.
