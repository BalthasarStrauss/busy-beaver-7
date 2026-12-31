(* SBC7_14551.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14551) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_00 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RA_1RG0LF_0RC1RD_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_01 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RF_0RG0LF_1RC0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_02 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RF_0RG1RC_0RA0LC_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_03 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RG_0RF1LD_0LA1RF_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_04 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0RE0LE_0RG0LF_1RC0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_05 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0LE0RA_1RF0LF_0RC1LD_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_06 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0LE0RA_1RF0LF_0RC1LD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14551_07 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LB_1RE0LE_0RF1LG_1LG1LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_14551_08 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LD_0LE0RF_1RA1LF_1RE1LG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_09 : ~halts (TM_from_str "1RB0RB_0RC---_1RD1RE_1LC1LF_1RF0LF_0RC1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14551_10 : ~halts (TM_from_str "1RB0RB_0RC---_1RD1RF_1RE0LF_0LF0LB_0RG1LE_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14551_11 : ~halts (TM_from_str "1RB0RB_0RC---_1RD1RG_0LE1LE_0RC1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14551_12 : ~halts (TM_from_str "1RB0RB_0RC0LA_1LD1RE_0LE0RA_1RF0LF_1LA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14551_13 : ~halts (TM_from_str "1RB0RB_0RC0LB_0LD0RG_1LE0RB_1RC1LF_0RB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14551_14 : ~halts (TM_from_str "1RB0RB_0RC0LB_0LD0RG_1LE1LF_1RC1LF_0RB1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
