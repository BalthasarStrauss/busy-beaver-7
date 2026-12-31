(* SBC7_13998.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13998) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13998_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC1LF_0LG---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13998_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC1RF_0LG---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_0LE0LG_1LA1RE_1RG0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13998_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0LF_1LD1LD_0LA0LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_1RA0RF_1RD1RD_0RA0RG_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0LG_1LA1RD_1RG0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0LG_1LA1RE_1RG0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0RF_1LA1RD_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13998_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0RF_1LA1RD_1RE1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0RF_1LA1RE_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LE0LG_1LA1RE_1RG0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LE0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE0LG_1LA1RE_1RG0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1RE0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_13998_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LE_1LA0RB_0LD1RD_1RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13998_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0LG_0LE---_1LA1RE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
