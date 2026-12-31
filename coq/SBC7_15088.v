(* SBC7_15088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_0LE---_1LA0LF_1RE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_0LE---_1LA0LF_1RF1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15088_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RA_1LE0RB_0LG0LA_0LD---_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RD_0LE---_1LA0LF_0RB1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RD_0LE---_1LA0LF_0RE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RD_0LE---_1LA0LF_0RF1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RD_0LE---_1LA0LF_1LE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RD_0LE---_1LA0LF_1RE1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15088_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1RD_0LE---_1LA0LF_1RF1LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15088_09 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_0RF---_1LC1LG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15088_10 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_0RF---_1RA1LG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15088_11 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_0RF---_1RC1LG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15088_12 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_1RF---_0LC1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15088_13 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_1RF---_0LD1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15088_14 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_1RF---_0RA1RA_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
