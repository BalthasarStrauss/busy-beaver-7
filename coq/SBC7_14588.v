(* SBC7_14588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_00 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_1LF1RG_1LD1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_01 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_1RF0RG_1LD1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_02 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_1RF1RB_1LD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_03 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_1RF1RB_1LD1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_04 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LF_1RF1RG_1LD1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_05 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_0RF1RB_0LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_06 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_0RF1RB_1LC---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_07 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_0RF1RB_1LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_08 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_1RF1RB_0LD---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_09 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_1RF1RB_0LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_10 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_1RF1RB_1LD---_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_11 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RA_1RE0LG_1RF1RB_1LD---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_12 : ~halts (TM_from_str "1RB0RB_1RC1RC_0RD0RE_0LE---_1LF0RB_1RA0LG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_13 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_0LF1RE_---0RD_0LG0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14588_14 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_0LF1RE_---0RD_0LG1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
