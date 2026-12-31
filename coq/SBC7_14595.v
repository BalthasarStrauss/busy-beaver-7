(* SBC7_14595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_0RB1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_1LC0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_1LC1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_1LD0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_1LD1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_1RC0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_1RC1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RE_1RE0LC_1LD0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RE_1RE0LC_1LD1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14595_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RE_1RF0LC_1LD0RB_---1RB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RF_1RC0LE_1LD1RC_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RF_1RC0LE_1LD1RE_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0LE_0LF1LE_1RF1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14595_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD---_0LE0RF_1RD1LE_1LA1LD_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14595_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LC_0LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
