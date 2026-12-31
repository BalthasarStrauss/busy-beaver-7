(* SBC7_15062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15062_00 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LG1RE_1LE0LA_0LC---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_01 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LE_1LE1RD_0LB1RA_1RB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_02 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0LG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_03 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LF_1LE0LG_0LB0RA_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_04 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LB1RG_1RF0LB_0RD0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15062_05 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE0LF_0LB0RA_0RG---_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15062_06 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE0LF_0LB0RA_1RG---_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15062_07 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1LF_0LB0RA_1RG---_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15062_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0LF_0RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_09 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0LG---_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15062_10 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0RG---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15062_11 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0RG---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15062_12 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RF_0LA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE1RB_0LB0RF_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15062_14 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1RE_1LE1RF_0LB---_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
