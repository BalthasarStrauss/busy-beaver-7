(* SBC7_14558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_00 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE0RA_1RB0RF_0LG---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_01 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE0RA_1RB1RF_0LG---_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_02 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE0RA_1RF0LB_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_03 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE0RF_1RB0LB_---1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_0LE1LF_1RB0LB_---1RG_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_1RB0LE_0RF0LB_0LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RE_1RB0LE_0RF0LB_0LD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14558_07 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RF_0LE0LA_1RB0LB_0RG---_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RG_0LE1RF_0RF0LB_0LA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_09 : ~halts (TM_from_str "1RB0RB_0RC1LE_0LD1RG_1RE0LB_1LF0RA_---0LG_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_10 : ~halts (TM_from_str "1RB0RB_0RC1LE_0LD1RG_1RE0LD_1LF0RA_---0LG_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_11 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE---_1RA0LB_1RC1LG_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_12 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE---_1RA0LB_1RC1LG_1RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_13 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE0LG_1RA0LB_1RC1LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14558_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD0RE_1RE0LG_1RA0LB_1RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
