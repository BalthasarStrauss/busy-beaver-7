(* SBC7_14594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14594_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_1LA1LE_0LF0RD_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14594_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_1LA1LE_0LF0RD_1RE1LF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14594_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_1RE1LD_0LD0RF_1LA1LE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14594_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_1RE1LD_0LD0RF_1LA1LE_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0LE_0LF0RE_---1LC_1RA0RB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0LE_0LF0RE_---1LC_1RA0RB_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0LE_0LF0RE_---1LC_1RA1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0LE_0LF0RE_---1LC_1RF1RG_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RC0LE_1LD1RC_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RC0LE_1LD1RE_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_0LC0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_0LC1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_0LD0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_0LD1RF_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14594_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_1RE0LC_0RB0RF_1LA---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
