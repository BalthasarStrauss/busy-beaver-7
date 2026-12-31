(* SBC7_20344.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20344) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20344_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RA_0LB0LE_1RF0LC_1RB---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20344_01 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RA_1LE0LE_1RA0LC_---0RE_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_02 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LD_1LE0LC_1RA0RC_1RA0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20344_03 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RD_0RB0LE_1LA1LF_1RB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20344_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0LE_1LC1RA_1LC0RF_0LC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_05 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0LD_0RE0RB_---1LF_1RA0LD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_06 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LB_0RF1LE_---1LF_1RA0RB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_07 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LD_0RB1LE_---1LF_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_08 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_0LF1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_09 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_1LA1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_10 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_1LB1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_11 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD1LG_1LF0RE_---1RD_0LA1RF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_1RD1RG_1RF0LE_---1LD_0RA1LF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_12 : ~halts (TM_from_str "1RB1RG_0LC---_0LC1RD_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20344_13 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LB1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20344_14 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_0LC1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
