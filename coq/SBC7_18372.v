(* SBC7_18372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_00 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0RF_1RE0LG_0LG1RF_1RC1RA_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_01 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0RF_1RE0LG_1LD1RF_1RC1RA_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_02 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0RF_1RE0LG_1LD1RF_1RC1RA_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18372_03 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1LE_1RA1RG_1LF0LC_1RD0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_04 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RB_1RE0LC_1RG0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_05 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RB_1RE0LC_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_06 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RC_1RE0LC_1RG0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_07 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1RC_1RE0LC_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18372_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RC1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RE0RE_1RA1RF_0RE0RD_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18372_10 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LB1RD_0RE0LG_0RA0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_18372_11 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LB1RD_0RE1RE_0RA0RF_1RE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18372_12 : ~halts (TM_from_str "1RB0LC_1LA0LC_1LB1RD_1LC0RE_0RA0RF_1RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1RB_1RE1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18372_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1RB_1RE1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
