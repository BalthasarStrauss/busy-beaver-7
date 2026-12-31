(* SBC7_18623.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18623) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18623_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1LG_0RC0LG_0LD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18623_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1LG_0RF0LB_1LD0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18623_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1RG_0RC0RG_0RC---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18623_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1RG_0RC0RG_1LE---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18623_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0RA0LA_1RC0LG_0RC---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18623_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_0RA0RF_1LA1RE_1RD0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18623_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_0RA0RF_1LA1RE_1RD0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18623_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC1LD_0LE---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18623_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC1LD_0LE---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18623_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC1LD_0LE---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18623_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC1LD_1LC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18623_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_0LA0LG_1LA1RE_1RG0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18623_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_0LA0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18623_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_0LA1RG_1LA1RE_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18623_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_1LA0RE_1RF1LG_1RD0RC_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
