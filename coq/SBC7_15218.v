(* SBC7_15218.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15218) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_00 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE1RB_0LB---_0RB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_01 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE1RB_0LB---_0RG0RA_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_02 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE1RB_0LB0LG_0RE0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_03 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE1RB_0LB1RE_0RE0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_04 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1LE1RB_0RC---_0LB1RA_0LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_05 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1RE1RB_0LC1LC_0LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1RE1RB_1LD1LC_0LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1LF_1RE1RB_1LE1LC_0LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RE_1LE1RF_0LB0LG_1RA---_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RE_1LE1RF_0LB0RF_1RA0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RF_1LE1RB_0LB0RA_1LA---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15218_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD1RF_1LE1RB_0LB0RG_0LA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15218_12 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_0LF1LE_0RB0RB_1RG1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15218_13 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_0RD1LE_1LF0RB_1RF1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15218_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RA_0RD1LE_1LF0RB_1RF1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.
