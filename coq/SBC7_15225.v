(* SBC7_15225.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15225) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15225_00 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_1LG0LE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15225_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD---_1RE0LE_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15225_02 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_0RC0LB_1LB1RF_0RD---_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15225_03 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15225_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1RB1RE_0RB1LF_1RD0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15225_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1LB_1RF0RC_1RD1LE_---1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15225_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RF_---0LE_0RF1LE_1RA1LB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15225_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RF_---0LE_0RF1LE_1RA1LB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15225_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_1LB0RF_1LB0LE_1RA---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15225_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_1LE---_1LB1RE_1RA0LE_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15225_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RF_1RE---_1LB1RE_1RA0LE_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15225_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LB_0LC---_1RG0RF_0LC1LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15225_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LB_0LC0RG_0RF1LE_---0LA_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15225_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LD_1LB0RF_1LB0LE_1RA1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15225_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1LF_1LB0LF_1RC0LC_0RE0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
