(* SBC7_20095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20095_00 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1LD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20095_01 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_20095_02 : ~halts (TM_from_str "1RB1RC_0RC0RG_0RD0RB_0LE1RF_1LD0LA_1LA0LF_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F F B [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20095_03 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LB0LD_1LE0RB_0LF0LC_1LA---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20095_04 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LB1RD_0LE---_1LF0LE_1RB0LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20095_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LB1RD_0LE---_1RB0LF_1LE0LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20095_06 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20095_07 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20095_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20095_09 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20095_10 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RA_0LE0LF_1RC0LC_1RE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20095_11 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD0LF_1LE0RA_1LC1LC_1LC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20095_12 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD1RE_1LA0LE_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20095_13 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD1RF_1LE0LA_0RB0LA_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20095_14 : ~halts (TM_from_str "1RB1RC_0RC1LA_0LD1RF_1LE0LA_1LF0LA_0RG---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
