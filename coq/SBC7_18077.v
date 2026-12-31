(* SBC7_18077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18077_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RG_1RF1LE_1LA1RD_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18077_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1RC_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18077_02 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RA1RD_0RE0LD_1RF---_1LB0RA_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18077_03 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD0LD_0RE1RA_1RF---_1LB0RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18077_04 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD0RF_0RE1LD_1LF1RA_0LG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18077_05 : ~halts (TM_from_str "1RB0LC_0LA0RC_1RD1RG_0RE0RF_0LF1LE_0RB1LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18077_06 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RC_1LE---_1RF0RF_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18077_07 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1RC_1LE---_1RF0RF_1RB1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18077_08 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_1RE---_1RF0RB_0RG0RF_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18077_09 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_1RA1RE_1RF0RF_0RG0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_18077_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RB1RE_0RA0RF_1RD0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18077_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RB1RE_0RA0RF_1RD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18077_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0LF_0RG1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18077_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_0LG0RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18077_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_1RE---_0RA0RF_1LG0LG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
