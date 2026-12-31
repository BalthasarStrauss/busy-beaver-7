(* SBC7_19266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19266_00 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_0LB1RE_1RF---_0RC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19266_01 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_0LC1RE_1RF---_0RC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19266_02 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_0RG1RE_1RF---_0RC0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19266_03 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_1LC1RE_1RF---_0RC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19266_04 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_1RB1RE_1RF---_0RC0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19266_05 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RD0LB_1RG1RE_1RF---_0RC0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19266_06 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LF_1LF0LE_0RC0LF_1RA0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RF_1RF0RE_0LC0RF_1LA0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19266_07 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1RF_0RB1LE_0LG0RC_0RE1LG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19266_08 : ~halts (TM_from_str "1RB0RG_1RC---_0RD1LA_1LE1RA_0LF1RF_1RC0LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19266_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RG_1LE0LD_1LF0LF_0LA0LA_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LG_1RE0RD_1RF0RF_0RA0RA_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19266_10 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LA_1RE0LD_0RF1LG_0LC1RB_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19266_11 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LG_1RF0LE_0RB1LF_1LC0RA_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19266_12 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_0LE0LD_1RF0LG_0RB0RD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_0RE0RD_1LF0RG_0LB0LD_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19266_13 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RF_0LE0LD_1RF0LG_0RB1RF_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LF_0RE0RD_1LF0RG_0LB1LF_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19266_14 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LE_1LC1RF_0LA1RD_0RC1RA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.
