(* SBC7_17335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17335_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD---_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_17335_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD---_1LF0LE_1LG1LD_1RA1RF_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17335_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD---_1RA0RE_0LE1LF_1LD0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17335_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_0LD---_1RF0LE_1LG1LD_1RA0RC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_17335_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RF_1LE1RE_0LF1LC_1RA1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17335_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1LE0LE_1RA0RF_0LC1LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17335_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1RF0LE_0LC0RE_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17335_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RF_1LF0LE_---1LD_1RA0RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17335_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LC_1LB0RF_1RF0RD_0RA1LE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17335_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RA_1LE---_0RA1LF_1LB0RE_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17335_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA---_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17335_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17335_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RF_1LB0RF_1LB0LE_1RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17335_13 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_1RA0RA_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17335_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_1RA0RA_0LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
