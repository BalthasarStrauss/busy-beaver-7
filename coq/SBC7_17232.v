(* SBC7_17232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_00 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_0RE0LB_1LF1LE_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_01 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_0RE0LC_1LF1LE_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17232_02 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_1LE0LB_1RF0RC_1LD1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_03 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_1LE0LB_1RF0RC_1RB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_04 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_1LE0LC_0RE1LF_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_05 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_1LE0LC_1RF0RC_1LD1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_06 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1LD_1LE0LC_1RF0RC_1RC1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_07 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LB1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_08 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_09 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LD1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_10 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LF1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_11 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0RB1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_12 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1LB1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17232_13 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RD_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17232_14 : ~halts (TM_from_str "1RB1RG_0LC---_0LE0LD_1LC1LE_0LF0RA_1RG0LA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RE0RD_1RC1RE_0RF0LA_1LG0RA_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
