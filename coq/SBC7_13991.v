(* SBC7_13991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13991_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LB1RD_1LA0RB_0LD1RD_1RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0LG_1LA1RE_1RD0RD_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0LG_1LA1RE_1RG1RD_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0LG_1LA1RE_1RG1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13991_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0LG_1LA1RG_1RE1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0LG_1LA1RG_1RG1RD_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1LB1RD_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1LB1RD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1LB1RD_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1RD1RD_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1RD1RD_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1RD1RD_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RE0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13991_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RE1RG_1LA1RE_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13991_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RF_1LA1LE_1RD1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
